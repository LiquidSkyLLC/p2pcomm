const toB64 = (u8) => {
  let bin = "";
  for (let i = 0; i < u8.length; i++) bin += String.fromCharCode(u8[i]);
  return btoa(bin);
};
const fromB64 = (b64) => Uint8Array.from(atob(b64), (c) => c.charCodeAt(0));
const encUtf8 = new TextEncoder();
const decUtf8 = new TextDecoder();

export const CryptoEncoding = { toB64, fromB64 };

let mlKemModule = null;
export async function loadMlKem() {
  if (mlKemModule !== null) return mlKemModule;
  try {
    mlKemModule = await import("./lib/ml-kem.bundle.js");
  } catch {
    mlKemModule = false;
  }
  return mlKemModule;
}

let myKeys = null;
let myEcdhKeyPair = null;
let sessionAesKey = null;
let sessionFingerprint = null;
let activeSuite = "None";
const peerCryptoSessions = new Map();
let strictPqHandshake = true;

function cipherRequiresPqHandshake(cipherName) {
  return String(cipherName || "").toUpperCase().includes("ML-KEM");
}
const transformedSenders = new WeakSet();
const transformedReceivers = new WeakSet();

function normPeerId(peerId) {
  return String(peerId || "").trim().toLowerCase();
}

function getPeerCryptoState(peerId, create = false) {
  const k = normPeerId(peerId);
  if (!k) return null;
  let st = peerCryptoSessions.get(k);
  if (!st && create) {
    st = {
      myKeys: null,
      myEcdhKeyPair: null,
      sessionAesKey: null,
      sessionFingerprint: null,
      activeSuite: "None",
      negotiatedFileCipher: "ML-KEM-1024+AES-GCM-256",
      sessionFileAesKey: null,
      sessionFileCtrKey: null,
      sessionFileGcm128Key: null,
      sessionFileRawSecret: null
    };
    peerCryptoSessions.set(k, st);
  }
  return st || null;
}

function resolveAesKeyForPeer(peerId) {
  const st = getPeerCryptoState(peerId, false);
  return (st && st.sessionAesKey) || sessionAesKey;
}

function resolveRawSecretForPeer(peerId) {
  const st = getPeerCryptoState(peerId, false);
  if (st && st.sessionFileRawSecret) return st.sessionFileRawSecret;
  return sessionFileRawSecret;
}


// --- Adaptive File Transfer Encryption Negotiation (benchmarks peer-supported ciphers) ---

const FILE_CIPHER_PROFILES = {
  "ML-KEM-1024+AES-GCM-256": { code: 0x01, mode: "GCM", length: 256, pqSafe: true,  tier: "pq",   rank: 1, label: "1. ML-KEM-1024+AES-GCM-256 (Most Secure PQ)" },
  "ML-KEM-768+AES-GCM-256":  { code: 0x02, mode: "GCM", length: 256, pqSafe: true,  tier: "pq",   rank: 2, label: "2. ML-KEM-768+AES-GCM-256 (Secure PQ)" },
  "AES-GCM-256":             { code: 0x04, mode: "GCM", length: 256, pqSafe: false, tier: "safe", rank: 3, label: "3. AES-GCM-256 (Secure • Not Quantum Safe)" }
};

function normalizeCipherName(name) {
  if (!name) return "ML-KEM-768+AES-GCM-256";
  const cleaned = String(name)
    .replace(/^\d+\.\s*/, "")
    .replace(/\s*\([^)]*\)\s*/g, "")
    .trim();
  return FILE_CIPHER_PROFILES[cleaned] ? cleaned : "ML-KEM-768+AES-GCM-256";
}

function getCipherTier(name) {
  const key = normalizeCipherName(name);
  return FILE_CIPHER_PROFILES[key]?.tier || "safe";
}

function isCipherQuantumSafe(name) {
  const key = normalizeCipherName(name);
  return Boolean(FILE_CIPHER_PROFILES[key]?.pqSafe);
}

let negotiatedFileCipher = "ML-KEM-1024+AES-GCM-256";
let sessionFileAesKey = null;
let sessionFileRawSecret = null;

async function deriveFileCipherKey(cipherName = "AES-GCM-256") {
  if (!sessionFileRawSecret) return null;
  const baseKey = await crypto.subtle.importKey("raw", sessionFileRawSecret, "HKDF", false, ["deriveKey"]);
  const info = encUtf8.encode(`SC-FILE-KEY-${cipherName}`);
  const salt = new Uint8Array(32);
  if (cipherName === "AES-GCM-128") {
    return crypto.subtle.deriveKey(
      { name: "HKDF", hash: "SHA-256", salt, info },
      baseKey,
      { name: "AES-GCM", length: 128 },
      false,
      ["encrypt", "decrypt"]
    );
  }
  if (cipherName === "AES-CTR-256") {
    return crypto.subtle.deriveKey(
      { name: "HKDF", hash: "SHA-256", salt, info },
      baseKey,
      { name: "AES-CTR", length: 256 },
      false,
      ["encrypt", "decrypt"]
    );
  }
  return crypto.subtle.deriveKey(
    { name: "HKDF", hash: "SHA-256", salt, info },
    baseKey,
    { name: "AES-GCM", length: 256 },
    false,
    ["encrypt", "decrypt"]
  );
}

async function getFileCipherKeyForHeader(headerByte) {
  const targetAlg = headerByte === 0x02 ? "AES-CTR-256" : headerByte === 0x03 ? "AES-GCM-128" : (negotiatedFileCipher.startsWith("ML-KEM") ? negotiatedFileCipher : "AES-GCM-256");
  if (negotiatedFileCipher === targetAlg && sessionFileAesKey) {
    return sessionFileAesKey;
  }
  if (sessionFileRawSecret) {
    const derived = await deriveFileCipherKey(targetAlg);
    if (derived) return derived;
  }
  if (headerByte === 0x01 && sessionAesKey) {
    return sessionAesKey;
  }
  throw new Error(`No compatible key available for cipher header 0x${Number(headerByte).toString(16)} (negotiated=${negotiatedFileCipher}, fp=${sessionFingerprint || "none"})`);
}

const TIER_CANDIDATES = {
  "ultra": ["ML-KEM-1024+AES-GCM-256", "ML-KEM-768+AES-GCM-256", "ML-KEM-512+AES-GCM-256"],
  "secure": ["AES-GCM-256", "CHACHA20-POLY1305", "AES-GCM-128"],
  "fast": ["AES-GCM-128", "AES-GCM-256"]
};

function pickFastestCipherForTier(tier, localScores = {}, peerScores = {}) {
  const list = TIER_CANDIDATES[tier] || TIER_CANDIDATES.secure;
  let best = list[0];
  let bestScore = -1;
  for (const name of list) {
    const ls = typeof localScores[name] === "number" ? localScores[name] : null;
    const ps = typeof peerScores[name] === "number" ? peerScores[name] : null;
    const combined = (ls !== null && ps !== null) ? Math.min(ls, ps) : (ls ?? ps ?? -1);
    if (combined > bestScore) {
      bestScore = combined;
      best = name;
    }
  }
  return { cipher: best, score: bestScore };
}

async function benchmarkFileCiphers() {
  const candidates = [negotiatedFileCipher, "ML-KEM-1024+AES-GCM-256", "ML-KEM-768+AES-GCM-256", "AES-GCM-256"];
  const sample = new Uint8Array(16384);
  crypto.getRandomValues(sample);
  const scores = {};
  for (const name of candidates) {
    try {
      const k = await deriveFileCipherKey(name) || await crypto.subtle.generateKey(
        name.startsWith("AES-CTR") ? { name: "AES-CTR", length: 256 } : { name: "AES-GCM", length: name.endsWith("128") ? 128 : 256 },
        false,
        ["encrypt", "decrypt"]
      );
      const t0 = performance.now();
      for (let i = 0; i < 6; i++) {
        if (name === "AES-CTR-256") {
          const counter = crypto.getRandomValues(new Uint8Array(16));
          await crypto.subtle.encrypt({ name: "AES-CTR", counter, length: 64 }, k, sample);
        } else {
          const iv = crypto.getRandomValues(new Uint8Array(12));
          await crypto.subtle.encrypt({ name: "AES-GCM", iv }, k, sample);
        }
      }
      const elapsed = Math.max(0.05, performance.now() - t0);
      const mbps = (sample.length * 6) / (1024 * 1024) / (elapsed / 1000);
      scores[name] = Number(mbps.toFixed(1));
    } catch {
      // Unsupported cipher skipped
    }
  }
  return scores;
}

async function deriveAesKey(sharedSecretBytes, suiteName) {
  sessionFileRawSecret = sharedSecretBytes instanceof Uint8Array ? sharedSecretBytes.slice() : new Uint8Array(sharedSecretBytes);
  const hash = await crypto.subtle.digest("SHA-256", sharedSecretBytes);
  sessionFingerprint = Array.from(new Uint8Array(hash).slice(0, 6))
    .map((b) => b.toString(16).padStart(2, "0"))
    .join(":")
    .toUpperCase();
  sessionAesKey = await crypto.subtle.importKey(
    "raw",
    hash,
    { name: "AES-GCM" },
    false,
    ["encrypt", "decrypt"]
  );
  activeSuite = suiteName;
  negotiatedFileCipher = FILE_CIPHER_PROFILES[negotiatedFileCipher] ? negotiatedFileCipher : "ML-KEM-1024+AES-GCM-256";
  sessionFileAesKey = await deriveFileCipherKey(negotiatedFileCipher);
  return sessionFingerprint;
}

export const CryptoLayer = {
  isReady(peerId = null) {
    if (peerId) {
      const st = getPeerCryptoState(peerId, false);
      if (st && st.sessionAesKey) return true;
    }
    return sessionAesKey !== null;
  },
  getFingerprint(peerId = null) {
    if (peerId) {
      const st = getPeerCryptoState(peerId, false);
      if (st && st.sessionFingerprint) return st.sessionFingerprint;
    }
    return sessionFingerprint;
  },
  getSuite(peerId = null) {
    if (peerId) {
      const st = getPeerCryptoState(peerId, false);
      if (st && st.activeSuite && st.activeSuite !== "None") return st.activeSuite;
    }
    return activeSuite;
  },
  getRawSecret(peerId = null) {
    const raw = resolveRawSecretForPeer(peerId);
    return raw ? raw.slice() : null;
  },
  setStrictPqForCipher(cipherName) {
    strictPqHandshake = cipherRequiresPqHandshake(cipherName);
    return strictPqHandshake;
  },
  isStrictPqHandshake() {
    return strictPqHandshake;
  },
  resetPeer(peerId) {
    const k = normPeerId(peerId);
    if (k) peerCryptoSessions.delete(k);
  },
  reset() {
    myKeys = null;
    myEcdhKeyPair = null;
    sessionAesKey = null;
    sessionFileAesKey = null;
    sessionFileRawSecret = null;
    negotiatedFileCipher = "ML-KEM-1024+AES-GCM-256";
    sessionFingerprint = null;
    activeSuite = "None";
    peerCryptoSessions.clear();
  },

  async createHandshakeInit(peerId = null) {
    const mod = await loadMlKem();
    const hasMlKem = Boolean(mod && mod.ml_kem768);
    if (strictPqHandshake && !hasMlKem) {
      throw new Error("Strict PQ mode blocked ECDH-P384 fallback: lib/ml-kem.bundle.js is missing.");
    }

    let ecdhKp = null;
    let ecdhB64 = null;
    if (!strictPqHandshake || !hasMlKem) {
      ecdhKp = await crypto.subtle.generateKey(
        { name: "ECDH", namedCurve: "P-384" },
        true,
        ["deriveBits"]
      );
      myEcdhKeyPair = ecdhKp;
      const rawEcdh = new Uint8Array(await crypto.subtle.exportKey("raw", ecdhKp.publicKey));
      ecdhB64 = toB64(rawEcdh);
    } else {
      myEcdhKeyPair = null;
    }

    if (hasMlKem) {
      const pqKp = mod.ml_kem768.keygen();
      myKeys = pqKp;
      const st = getPeerCryptoState(peerId, true);
      if (st) {
        st.myEcdhKeyPair = ecdhKp;
        st.myKeys = pqKp;
      }
      const payload = { alg: "ML-KEM-768", pubKey: toB64(pqKp.publicKey) };
      if (!strictPqHandshake && ecdhB64) payload.ecdhPubKey = ecdhB64;
      return payload;
    }

    const st = getPeerCryptoState(peerId, true);
    if (st) {
      st.myEcdhKeyPair = ecdhKp;
      st.myKeys = null;
    }
    return { alg: "ECDH-P384", pubKey: ecdhB64, ecdhPubKey: ecdhB64 };
  },

  async respondHandshake(initPayload, peerId = null) {
    const mod = await loadMlKem();
    if (initPayload?.alg === "ML-KEM-768" && mod && mod.ml_kem768) {
      const { cipherText, sharedSecret } = mod.ml_kem768.encapsulate(fromB64(initPayload.pubKey));
      const fp = await deriveAesKey(sharedSecret, "ML-KEM-768 + AES-256-GCM");
      const st = getPeerCryptoState(peerId, true);
      if (st) {
        st.sessionAesKey = sessionAesKey;
        st.sessionFileRawSecret = sessionFileRawSecret;
        st.sessionFileAesKey = sessionFileAesKey;
        st.sessionFingerprint = fp;
        st.activeSuite = "ML-KEM-768 + AES-256-GCM";
      }
      return { alg: "ML-KEM-768", cipherText: toB64(cipherText) };
    }
    if (strictPqHandshake) {
      throw new Error(`Strict PQ mode rejected non-ML-KEM handshake offer: ${initPayload?.alg || "unknown"}`);
    }
    const ecdhKeyB64 = initPayload?.ecdhPubKey || (initPayload?.alg === "ECDH-P384" ? initPayload.pubKey : null);
    if (!ecdhKeyB64) {
      throw new Error("Peer offered ML-KEM-768 without ECDH fallback, and lib/ml-kem.bundle.js is missing locally.");
    }
    const peerPub = await crypto.subtle.importKey(
      "raw",
      fromB64(ecdhKeyB64),
      { name: "ECDH", namedCurve: "P-384" },
      false,
      []
    );
    const kp = await crypto.subtle.generateKey(
      { name: "ECDH", namedCurve: "P-384" },
      true,
      ["deriveBits"]
    );
    const bits = await crypto.subtle.deriveBits({ name: "ECDH", public: peerPub }, kp.privateKey, 384);
    const fp = await deriveAesKey(new Uint8Array(bits), "ECDH-P384 + AES-256-GCM");
    const st = getPeerCryptoState(peerId, true);
    if (st) {
      st.sessionAesKey = sessionAesKey;
      st.sessionFileRawSecret = sessionFileRawSecret;
      st.sessionFileAesKey = sessionFileAesKey;
      st.sessionFingerprint = fp;
      st.activeSuite = "ECDH-P384 + AES-256-GCM";
    }
    const rawPub = new Uint8Array(await crypto.subtle.exportKey("raw", kp.publicKey));
    return { alg: "ECDH-P384", pubKey: toB64(rawPub) };
  },

  async finalizeHandshake(respPayload, peerId = null) {
    const st = getPeerCryptoState(peerId, false);
    const activeMyKeys = (st && st.myKeys) || myKeys;
    const activeEcdhKp = (st && st.myEcdhKeyPair) || myEcdhKeyPair;
    const mod = await loadMlKem();
    if (respPayload?.alg === "ML-KEM-768" && mod && mod.ml_kem768 && activeMyKeys) {
      const sharedSecret = mod.ml_kem768.decapsulate(fromB64(respPayload.cipherText), activeMyKeys.secretKey);
      const fp = await deriveAesKey(sharedSecret, "ML-KEM-768 + AES-256-GCM");
      if (st) {
        st.sessionAesKey = sessionAesKey;
        st.sessionFileRawSecret = sessionFileRawSecret;
        st.sessionFileAesKey = sessionFileAesKey;
        st.sessionFingerprint = fp;
        st.activeSuite = "ML-KEM-768 + AES-256-GCM";
      }
      return;
    }
    if (strictPqHandshake) {
      throw new Error(`Strict PQ mode rejected non-ML-KEM handshake response: ${respPayload?.alg || "unknown"}`);
    }
    if (respPayload?.alg === "ECDH-P384" && activeEcdhKp) {
      const peerPub = await crypto.subtle.importKey(
        "raw",
        fromB64(respPayload.pubKey),
        { name: "ECDH", namedCurve: "P-384" },
        false,
        []
      );
      const bits = await crypto.subtle.deriveBits({ name: "ECDH", public: peerPub }, activeEcdhKp.privateKey, 384);
      const fp = await deriveAesKey(new Uint8Array(bits), "ECDH-P384 + AES-256-GCM");
      if (st) {
        st.sessionAesKey = sessionAesKey;
        st.sessionFileRawSecret = sessionFileRawSecret;
        st.sessionFileAesKey = sessionFileAesKey;
        st.sessionFingerprint = fp;
        st.activeSuite = "ECDH-P384 + AES-256-GCM";
      }
      return;
    }
    throw new Error("Unable to finalize cryptographic handshake with peer.");
  },

  async encryptText(plaintext, peerId = null) {
    const key = resolveAesKeyForPeer(peerId);
    if (!key) throw new Error("Encrypted session not established");
    const iv = crypto.getRandomValues(new Uint8Array(12));
    const encoded = encUtf8.encode(plaintext);
    const cipher = new Uint8Array(
      await crypto.subtle.encrypt({ name: "AES-GCM", iv }, key, encoded)
    );
    const combined = new Uint8Array(iv.length + cipher.length);
    combined.set(iv, 0);
    combined.set(cipher, iv.length);
    return toB64(combined);
  },

  async decryptText(b64Payload, peerId = null) {
    const key = resolveAesKeyForPeer(peerId);
    if (!key) throw new Error("Encrypted session not established");
    const combined = fromB64(b64Payload);
    if (combined.length < 28) throw new Error("Encrypted frame too short");
    const iv = combined.slice(0, 12);
    const cipher = combined.slice(12);
    const plain = await crypto.subtle.decrypt({ name: "AES-GCM", iv }, key, cipher);
    return decUtf8.decode(plain);
  },

  // Binary AES-256-GCM envelope for encrypted file chunks: [0x01][12-byte IV][ciphertext + 16-byte tag]

  async createCipherAttestation(batchId, cipherName) {
    const target = normalizeCipherName(cipherName || negotiatedFileCipher);
    const keyMaterial = sessionFileRawSecret && sessionFileRawSecret.length > 0
      ? sessionFileRawSecret
      : encUtf8.encode("SC-CIPHER-ATTEST-FALLBACK");
    const digest = await crypto.subtle.digest("SHA-256", keyMaterial);
    const hmacKey = await crypto.subtle.importKey("raw", digest, { name: "HMAC", hash: "SHA-256" }, false, ["sign"]);
    const msg = encUtf8.encode(`SC-CIPHER-ATTEST-V1|${batchId}|${target}|${sessionFingerprint || ""}`);
    const sig = new Uint8Array(await crypto.subtle.sign("HMAC", hmacKey, msg));
    return { cipher: target, sigB64: toB64(sig), fingerprint: sessionFingerprint || "" };
  },
  async verifyCipherAttestation(batchId, cipherName, sigB64) {
    if (!sigB64) return false;
    const target = normalizeCipherName(cipherName || negotiatedFileCipher);
    const keyMaterial = sessionFileRawSecret && sessionFileRawSecret.length > 0
      ? sessionFileRawSecret
      : encUtf8.encode("SC-CIPHER-ATTEST-FALLBACK");
    const digest = await crypto.subtle.digest("SHA-256", keyMaterial);
    const hmacKey = await crypto.subtle.importKey("raw", digest, { name: "HMAC", hash: "SHA-256" }, false, ["verify"]);
    const msg = encUtf8.encode(`SC-CIPHER-ATTEST-V1|${batchId}|${target}|${sessionFingerprint || ""}`);
    return crypto.subtle.verify("HMAC", hmacKey, fromB64(sigB64), msg);
  },
  getFileCipher() {
    return negotiatedFileCipher;
  },
  getSupportedFileCiphers() {
    return Object.keys(FILE_CIPHER_PROFILES);
  },
  isQuantumSafeCipher(name) {
    const key = normalizeCipherName(name || negotiatedFileCipher);
    return Boolean(FILE_CIPHER_PROFILES[key]?.pqSafe);
  },
  getCipherTier(name) {
    return getCipherTier(name || negotiatedFileCipher);
  },
  getCipherHeaderByte(name) {
    return FILE_CIPHER_PROFILES[normalizeCipherName(name || negotiatedFileCipher)]?.code || 0x01;
  },
  cipherNameFromHeaderByte(byteVal) {
    for (const [k, v] of Object.entries(FILE_CIPHER_PROFILES)) {
      if (v.code === Number(byteVal)) return k;
    }
    return "AES-GCM-256";
  },
  async setFileCipher(cipherName) {
    const target = normalizeCipherName(cipherName);
    const profile = FILE_CIPHER_PROFILES[target] || FILE_CIPHER_PROFILES["ML-KEM-768+AES-GCM-256"];
    negotiatedFileCipher = target;
    const derived = await deriveFileCipherKey(
      profile.mode === "CTR" ? "AES-CTR-256" : (profile.length === 128 ? "AES-GCM-128" : "AES-GCM-256")
    );
    sessionFileAesKey = derived || sessionAesKey || null;
    return negotiatedFileCipher;
  },
  benchmarkFileCiphers,
  pickFastestCipherForTier,
  async encryptFileChunk(plainBytes, aadLabel = "SC-FILE-CHUNK-V1") {
    if (negotiatedFileCipher === "AES-CTR-256") {
      const ctrKey = sessionFileCtrKey || (sessionFileRawSecret ? (sessionFileCtrKey = await deriveFileCipherKey("AES-CTR-256")) : null);
      if (!ctrKey) throw new Error("Encrypted CTR session not established");
      const counter = crypto.getRandomValues(new Uint8Array(16));
      const cipher = new Uint8Array(await crypto.subtle.encrypt({ name: "AES-CTR", counter, length: 64 }, ctrKey, plainBytes));
      const out = new Uint8Array(1 + counter.length + cipher.length);
      out[0] = 0x02;
      out.set(counter, 1);
      out.set(cipher, 1 + counter.length);
      return out;
    }
    const is128 = negotiatedFileCipher === "AES-GCM-128";
    const key = is128
      ? (sessionFileGcm128Key || (sessionFileRawSecret ? (sessionFileGcm128Key = await deriveFileCipherKey("AES-GCM-128")) : null))
      : (sessionFileAesKey || sessionAesKey);
    if (!key) throw new Error("Encrypted session not established");
    const iv = crypto.getRandomValues(new Uint8Array(12));
    const aad = encUtf8.encode(aadLabel);
    const cipher = new Uint8Array(await crypto.subtle.encrypt({ name: "AES-GCM", iv, additionalData: aad }, key, plainBytes));
    const out = new Uint8Array(1 + iv.length + cipher.length);
    out[0] = is128 ? 0x03 : 0x01;
    out.set(iv, 1);
    out.set(cipher, 1 + iv.length);
    return out;
  },
  async decryptFileChunk(rawBuffer, aadLabel = "SC-FILE-CHUNK-V1") {
    const data = rawBuffer instanceof Uint8Array ? rawBuffer : new Uint8Array(rawBuffer);
    if (data.length < 18) throw new Error("Invalid encrypted binary frame");
    const headerByte = data[0];
    const validCodes = new Set(Object.values(FILE_CIPHER_PROFILES).map(p => p.code));
    if (!validCodes.has(headerByte)) {
      throw new Error("Unsupported file chunk cipher header");
    }
    const cipherName = CryptoLayer.cipherNameFromHeaderByte(headerByte);
    const key = await getFileCipherKeyForHeader(headerByte === 0x02 ? 0x02 : (headerByte === 0x03 ? 0x03 : 0x01));
    if (cipherName.includes("CTR")) {
      const counter = data.slice(1, 17);
      const cipher = data.slice(17);
      const plain = await crypto.subtle.decrypt({ name: "AES-CTR", counter, length: 64 }, key, cipher);
      return new Uint8Array(plain);
    }
    const iv = data.slice(1, 13);
    const cipher = data.slice(13);
    const aad = encUtf8.encode(aadLabel);
    const plain = await crypto.subtle.decrypt({ name: "AES-GCM", iv, additionalData: aad }, key, cipher);
    return new Uint8Array(plain);
  },
  async encryptBytes(plainBytes, aadLabel = "SC-FILE-CHUNK-V1") {
    if (!sessionAesKey) throw new Error("Encrypted session not established");
    const iv = crypto.getRandomValues(new Uint8Array(12));
    const aad = encUtf8.encode(aadLabel);
    const cipher = new Uint8Array(
      await crypto.subtle.encrypt({ name: "AES-GCM", iv, additionalData: aad }, sessionAesKey, plainBytes)
    );
    const out = new Uint8Array(1 + iv.length + cipher.length);
    out[0] = 0x01;
    out.set(iv, 1);
    out.set(cipher, 1 + iv.length);
    return out;
  },

  async decryptBytes(rawBuffer, aadLabel = "SC-FILE-CHUNK-V1") {
    if (!sessionAesKey) throw new Error("Encrypted session not established");
    const data = rawBuffer instanceof Uint8Array ? rawBuffer : new Uint8Array(rawBuffer);
    if (data.length < 29 || data[0] !== 0x01) {
      throw new Error("Invalid encrypted binary frame");
    }
    const iv = data.slice(1, 13);
    const cipher = data.slice(13);
    const aad = encUtf8.encode(aadLabel);
    const plain = await crypto.subtle.decrypt({ name: "AES-GCM", iv, additionalData: aad }, sessionAesKey, cipher);
    return new Uint8Array(plain);
  },

  attachSenderTransform(sender) {
    if (!sender || !sender.createEncodedStreams) return;
    if (transformedSenders.has(sender)) return;
    let streams;
    try {
      streams = sender.createEncodedStreams();
      transformedSenders.add(sender);
    } catch (err) {
      console.warn("Secure Comm: attachSenderTransform skipped:", err?.name, err?.message);
      return;
    }
    const { readable, writable } = streams;
    const transform = new TransformStream({
      async transform(frame, controller) {
        if (!sessionAesKey) return; // Never send plaintext frames
        try {
          const iv = crypto.getRandomValues(new Uint8Array(12));
          const cipher = new Uint8Array(
            await crypto.subtle.encrypt({ name: "AES-GCM", iv }, sessionAesKey, frame.data)
          );
          const out = new Uint8Array(iv.length + cipher.length);
          out.set(iv, 0);
          out.set(cipher, iv.length);
          frame.data = out.buffer;
          controller.enqueue(frame);
        } catch {
          // Drop frame rather than transmitting unencrypted media
        }
      }
    });
    readable.pipeThrough(transform).pipeTo(writable).catch(() => {});
  },

  attachReceiverTransform(receiver) {
    if (!receiver || !receiver.createEncodedStreams) return;
    if (transformedReceivers.has(receiver)) return;
    let streams;
    try {
      streams = receiver.createEncodedStreams();
      transformedReceivers.add(receiver);
    } catch (err) {
      console.warn("Secure Comm: attachReceiverTransform skipped:", err?.name, err?.message);
      return;
    }
    const { readable, writable } = streams;
    const transform = new TransformStream({
      async transform(frame, controller) {
        if (!sessionAesKey || frame.data.byteLength <= 28) return;
        try {
          const data = new Uint8Array(frame.data);
          const iv = data.slice(0, 12);
          const cipher = data.slice(12);
          frame.data = await crypto.subtle.decrypt({ name: "AES-GCM", iv }, sessionAesKey, cipher);
          controller.enqueue(frame);
        } catch {
          // Drop unauthenticated frames
        }
      }
    });
    readable.pipeThrough(transform).pipeTo(writable).catch(() => {});
  }
};

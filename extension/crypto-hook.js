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
const transformedSenders = new WeakSet();
const transformedReceivers = new WeakSet();

async function deriveAesKey(sharedSecretBytes, suiteName) {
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
  return sessionFingerprint;
}

export const CryptoLayer = {
  isReady() {
    return sessionAesKey !== null;
  },
  getFingerprint() {
    return sessionFingerprint;
  },
  getSuite() {
    return activeSuite;
  },
  reset() {
    myKeys = null;
    myEcdhKeyPair = null;
    sessionAesKey = null;
    sessionFingerprint = null;
    activeSuite = "None";
  },

  async createHandshakeInit() {
    // Always generate an ECDH-P384 fallback keypair so peers without ml-kem.bundle.js can still connect seamlessly
    myEcdhKeyPair = await crypto.subtle.generateKey(
      { name: "ECDH", namedCurve: "P-384" },
      true,
      ["deriveBits"]
    );
    const rawEcdh = new Uint8Array(await crypto.subtle.exportKey("raw", myEcdhKeyPair.publicKey));
    const ecdhB64 = toB64(rawEcdh);

    const mod = await loadMlKem();
    if (mod && mod.ml_kem768) {
      myKeys = mod.ml_kem768.keygen();
      return { alg: "ML-KEM-768", pubKey: toB64(myKeys.publicKey), ecdhPubKey: ecdhB64 };
    }
    return { alg: "ECDH-P384", pubKey: ecdhB64, ecdhPubKey: ecdhB64 };
  },

  async respondHandshake(initPayload) {
    const mod = await loadMlKem();
    if (initPayload.alg === "ML-KEM-768" && mod && mod.ml_kem768) {
      const { cipherText, sharedSecret } = mod.ml_kem768.encapsulate(fromB64(initPayload.pubKey));
      await deriveAesKey(sharedSecret, "ML-KEM-768 + AES-256-GCM");
      return { alg: "ML-KEM-768", cipherText: toB64(cipherText) };
    }
    const ecdhKeyB64 = initPayload.ecdhPubKey || (initPayload.alg === "ECDH-P384" ? initPayload.pubKey : null);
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
    await deriveAesKey(new Uint8Array(bits), "ECDH-P384 + AES-256-GCM");
    const rawPub = new Uint8Array(await crypto.subtle.exportKey("raw", kp.publicKey));
    return { alg: "ECDH-P384", pubKey: toB64(rawPub) };
  },

  async finalizeHandshake(respPayload) {
    const mod = await loadMlKem();
    if (respPayload.alg === "ML-KEM-768" && mod && mod.ml_kem768 && myKeys) {
      const sharedSecret = mod.ml_kem768.decapsulate(fromB64(respPayload.cipherText), myKeys.secretKey);
      await deriveAesKey(sharedSecret, "ML-KEM-768 + AES-256-GCM");
      return;
    }
    if (respPayload.alg === "ECDH-P384" && myEcdhKeyPair) {
      const peerPub = await crypto.subtle.importKey(
        "raw",
        fromB64(respPayload.pubKey),
        { name: "ECDH", namedCurve: "P-384" },
        false,
        []
      );
      const bits = await crypto.subtle.deriveBits({ name: "ECDH", public: peerPub }, myEcdhKeyPair.privateKey, 384);
      await deriveAesKey(new Uint8Array(bits), "ECDH-P384 + AES-256-GCM");
      return;
    }
    throw new Error("Unable to finalize cryptographic handshake with peer.");
  },

  async encryptText(plaintext) {
    if (!sessionAesKey) throw new Error("Encrypted session not established");
    const iv = crypto.getRandomValues(new Uint8Array(12));
    const encoded = encUtf8.encode(plaintext);
    const cipher = new Uint8Array(
      await crypto.subtle.encrypt({ name: "AES-GCM", iv }, sessionAesKey, encoded)
    );
    const combined = new Uint8Array(iv.length + cipher.length);
    combined.set(iv, 0);
    combined.set(cipher, iv.length);
    return toB64(combined);
  },

  async decryptText(b64Payload) {
    if (!sessionAesKey) throw new Error("Encrypted session not established");
    const combined = fromB64(b64Payload);
    if (combined.length < 28) throw new Error("Encrypted frame too short");
    const iv = combined.slice(0, 12);
    const cipher = combined.slice(12);
    const plain = await crypto.subtle.decrypt({ name: "AES-GCM", iv }, sessionAesKey, cipher);
    return decUtf8.decode(plain);
  },

  // Binary AES-256-GCM envelope for encrypted file chunks: [0x01][12-byte IV][ciphertext + 16-byte tag]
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

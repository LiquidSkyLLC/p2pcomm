import { CryptoEncoding, loadMlKem } from "./crypto-hook.js";
import { DRIVE_VAULT_KEY_FILENAME } from "./config.js";

const { toB64, fromB64 } = CryptoEncoding;
const encUtf8 = new TextEncoder();
const decUtf8 = new TextDecoder();

const IDB_NAME = "SecureCommVaultDB";
const IDB_STORE = "keys";
const DEVICE_KEY_ID = "device-storage-aes-gcm-v1";
const PBKDF2_ITERS = 600000;
const VAULT_AAD = "SC-VAULT-SESSION-V1";
const WRAP_AAD = "SC-VAULT-PRIVKEY-WRAP-V1";

const LEGACY_PLAINTEXT_KEYS = [
  "savedUser",
  "savedServerUrl",
  "permState",
  "nicknames",
  "callHistory",
  "importedContacts",
  "standaloneBounds",
  "autoResumeOnce"
];

let cachedDeviceKey = null;
let unlockedVaultPriv = null; // { alg, ecdhPrivCryptoKey, mlKemSecretBytes? } — NEVER persisted plaintext
let unlockIdleTimer = null;
const VAULT_IDLE_LOCK_MS = 120000; // 2 minutes

// --- IndexedDB for non-extractable local storage AES-256-GCM key ---
function openKeyDb() {
  return new Promise((resolve, reject) => {
    const req = indexedDB.open(IDB_NAME, 1);
    req.onupgradeneeded = () => {
      const db = req.result;
      if (!db.objectStoreNames.contains(IDB_STORE)) {
        db.createObjectStore(IDB_STORE);
      }
    };
    req.onsuccess = () => resolve(req.result);
    req.onerror = () => reject(req.error || new Error("IndexedDB unavailable"));
  });
}

async function getDeviceStorageKey() {
  if (cachedDeviceKey) return cachedDeviceKey;
  const db = await openKeyDb();
  const existing = await new Promise((resolve, reject) => {
    const tx = db.transaction(IDB_STORE, "readonly");
    const req = tx.objectStore(IDB_STORE).get(DEVICE_KEY_ID);
    req.onsuccess = () => resolve(req.result || null);
    req.onerror = () => reject(req.error);
  });
  if (existing) {
    cachedDeviceKey = existing;
    return existing;
  }
  const key = await crypto.subtle.generateKey(
    { name: "AES-GCM", length: 256 },
    false, // Non-extractable: JS cannot read out raw key bytes
    ["encrypt", "decrypt"]
  );
  await new Promise((resolve, reject) => {
    const tx = db.transaction(IDB_STORE, "readwrite");
    const req = tx.objectStore(IDB_STORE).put(key, DEVICE_KEY_ID);
    req.onsuccess = () => resolve();
    req.onerror = () => reject(req.error);
  });
  cachedDeviceKey = key;
  return key;
}

function sendBg(msg) {
  return new Promise((resolve) => {
    chrome.runtime.sendMessage(msg, (res) => {
      if (chrome.runtime.lastError) {
        resolve({ ok: false, error: chrome.runtime.lastError.message });
        return;
      }
      resolve(res || { ok: false, error: "No response from extension background." });
    });
  });
}

async function hkdfDeriveAesKey(ikmBytes, saltBytes, infoStr, usages = ["encrypt", "decrypt"]) {
  const baseKey = await crypto.subtle.importKey("raw", ikmBytes, "HKDF", false, ["deriveKey"]);
  return crypto.subtle.deriveKey(
    {
      name: "HKDF",
      hash: "SHA-256",
      salt: saltBytes,
      info: encUtf8.encode(infoStr)
    },
    baseKey,
    { name: "AES-GCM", length: 256 },
    false,
    usages
  );
}

async function pbkdf2DeriveAesKey(passphrase, saltBytes) {
  const baseKey = await crypto.subtle.importKey(
    "raw",
    encUtf8.encode(passphrase),
    "PBKDF2",
    false,
    ["deriveKey"]
  );
  return crypto.subtle.deriveKey(
    {
      name: "PBKDF2",
      hash: "SHA-256",
      salt: saltBytes,
      iterations: PBKDF2_ITERS
    },
    baseKey,
    { name: "AES-GCM", length: 256 },
    false,
    ["encrypt", "decrypt"]
  );
}

async function aesGcmWrapBytes(aesKey, plainBytes, aadLabel) {
  const iv = crypto.getRandomValues(new Uint8Array(12));
  const ct = new Uint8Array(
    await crypto.subtle.encrypt({ name: "AES-GCM", iv, additionalData: encUtf8.encode(aadLabel) }, aesKey, plainBytes)
  );
  return { iv: toB64(iv), ct: toB64(ct) };
}

async function aesGcmUnwrapBytes(aesKey, ivB64, ctB64, aadLabel) {
  const iv = fromB64(ivB64);
  const ct = fromB64(ctB64);
  const plain = await crypto.subtle.decrypt(
    { name: "AES-GCM", iv, additionalData: encUtf8.encode(aadLabel) },
    aesKey,
    ct
  );
  return new Uint8Array(plain);
}

// --- Encrypted Local Storage (replaces plaintext chrome.storage.local keys) ---
async function setLocal(key, value) {
  const devKey = await getDeviceStorageKey();
  const plain = encUtf8.encode(JSON.stringify(value));
  const env = await aesGcmWrapBytes(devKey, plain, `SC-LOCAL-${key}`);
  await chrome.storage.local.set({ [`enc_${key}`]: { v: 1, ...env } });
}

async function getLocal(key, defaultValue = null) {
  const encKey = `enc_${key}`;
  const res = await chrome.storage.local.get([encKey]);
  const entry = res[encKey];
  if (!entry || entry.v !== 1 || !entry.iv || !entry.ct) return defaultValue;
  try {
    const devKey = await getDeviceStorageKey();
    const plain = await aesGcmUnwrapBytes(devKey, entry.iv, entry.ct, `SC-LOCAL-${key}`);
    return JSON.parse(decUtf8.decode(plain));
  } catch {
    return defaultValue;
  }
}

async function removeLocal(key) {
  await chrome.storage.local.remove([`enc_${key}`]);
}

async function migratePlaintextLocalStorage() {
  const res = await chrome.storage.local.get(LEGACY_PLAINTEXT_KEYS);
  const toDelete = [];
  for (const k of LEGACY_PLAINTEXT_KEYS) {
    if (res[k] !== undefined) {
      const existing = await getLocal(k, undefined);
      if (existing === undefined) {
        await setLocal(k, res[k]);
      }
      toDelete.push(k);
    }
  }
  if (toDelete.length > 0) {
    await chrome.storage.local.remove(toDelete);
  }
}

// --- Legacy OS / Non-Biometric Detection & Timeout Helper ---
function withTimeout(promise, ms, errMsg = "Operation timed out.") {
  return new Promise((resolve, reject) => {
    const t = setTimeout(() => reject(new Error(errMsg)), ms);
    Promise.resolve(promise).then(
      (v) => { clearTimeout(t); resolve(v); },
      (e) => { clearTimeout(t); reject(e); }
    );
  });
}

async function isPlatformBiometricAvailable() {
  try {
    if (typeof window === "undefined" || !window.PublicKeyCredential || !navigator.credentials) {
      return false;
    }
    if (typeof PublicKeyCredential.isUserVerifyingPlatformAuthenticatorAvailable !== "function") {
      return false;
    }
    return await withTimeout(
      PublicKeyCredential.isUserVerifyingPlatformAuthenticatorAvailable(),
      2500,
      "Biometric check timed out"
    );
  } catch {
    return false;
  }
}

async function tryRegisterVaultBiometric(userEmail, userName) {
  const available = await isPlatformBiometricAvailable();
  if (!available) return { ok: false, prfEnabled: false, prfSalt: null };
  try {
    const res = await withTimeout(
      registerVaultBiometric(userEmail, userName),
      20000,
      "Biometric registration timed out."
    );
    return { ok: true, ...res };
  } catch {
    return { ok: false, prfEnabled: false, prfSalt: null };
  }
}

// --- WebAuthn Biometric Ceremonies (with PRF hardware key derivation check) ---
async function registerVaultBiometric(userEmail, userName) {
  const prfSalt = crypto.getRandomValues(new Uint8Array(32));
  const cred = await navigator.credentials.create({
    publicKey: {
      challenge: crypto.getRandomValues(new Uint8Array(32)),
      rp: { name: "Secure Comm Vault" },
      user: {
        id: encUtf8.encode(userEmail.toLowerCase()),
        name: userEmail,
        displayName: userName || userEmail
      },
      pubKeyCredParams: [
        { type: "public-key", alg: -7 },
        { type: "public-key", alg: -257 }
      ],
      authenticatorSelection: {
        authenticatorAttachment: "platform",
        userVerification: "required"
      },
      extensions: { prf: {} }
    }
  });
  const credId = Array.from(new Uint8Array(cred.rawId));
  const extResults = cred.getClientExtensionResults ? cred.getClientExtensionResults() : {};
  const prfEnabled = Boolean(extResults?.prf?.enabled);
  await chrome.storage.local.set({ bioCredId: credId });
  return { credId, prfEnabled, prfSalt };
}

async function verifyBiometric(prfSaltBytes = null) {
  const { bioCredId } = await chrome.storage.local.get(["bioCredId"]);
  if (!bioCredId || !Array.isArray(bioCredId) || bioCredId.length === 0) {
    throw new Error("Biometric credential not registered yet.");
  }
  const publicKey = {
    challenge: crypto.getRandomValues(new Uint8Array(32)),
    allowCredentials: [{ type: "public-key", id: new Uint8Array(bioCredId) }],
    userVerification: "required"
  };
  if (prfSaltBytes) {
    publicKey.extensions = { prf: { eval: { first: prfSaltBytes } } };
  }
  const assertion = await navigator.credentials.get({ publicKey });
  const extResults = assertion.getClientExtensionResults ? assertion.getClientExtensionResults() : {};
  const prfOut = extResults?.prf?.results?.first ? new Uint8Array(extResults.prf.results.first) : null;
  return { ok: true, prfOut };
}

// --- Vault Asymmetric Keypair (Hybrid ML-KEM-768 + ECDH-P384 when lib available, else ECDH-P384) ---
async function generateVaultKeypair() {
  const ecdhKp = await crypto.subtle.generateKey(
    { name: "ECDH", namedCurve: "P-384" },
    true,
    ["deriveBits"]
  );
  const ecdhPubRaw = new Uint8Array(await crypto.subtle.exportKey("raw", ecdhKp.publicKey));
  const ecdhPrivJwk = await crypto.subtle.exportKey("jwk", ecdhKp.privateKey);

  const mod = await loadMlKem();
  if (mod && mod.ml_kem768) {
    const pqKp = mod.ml_kem768.keygen();
    return {
      publicBundle: {
        alg: "ML-KEM-768+ECDH-P384+AES-256-GCM",
        ecdhPub: toB64(ecdhPubRaw),
        mlKemPub: toB64(pqKp.publicKey)
      },
      privateBundle: {
        alg: "ML-KEM-768+ECDH-P384+AES-256-GCM",
        ecdhPrivJwk,
        mlKemPriv: toB64(pqKp.secretKey)
      }
    };
  }

  return {
    publicBundle: {
      alg: "ECDH-P384+AES-256-GCM",
      ecdhPub: toB64(ecdhPubRaw)
    },
    privateBundle: {
      alg: "ECDH-P384+AES-256-GCM",
      ecdhPrivJwk
    }
  };
}

async function importVaultPrivateBundle(privBundle) {
  const ecdhPrivCryptoKey = await crypto.subtle.importKey(
    "jwk",
    privBundle.ecdhPrivJwk,
    { name: "ECDH", namedCurve: "P-384" },
    false,
    ["deriveBits"]
  );
  return {
    alg: privBundle.alg,
    ecdhPrivCryptoKey,
    mlKemSecretBytes: privBundle.mlKemPriv ? fromB64(privBundle.mlKemPriv) : null
  };
}

function resetIdleLockTimer(onAutoLock) {
  if (unlockIdleTimer) clearTimeout(unlockIdleTimer);
  unlockIdleTimer = setTimeout(() => {
    lockVault();
    if (typeof onAutoLock === "function") onAutoLock();
  }, VAULT_IDLE_LOCK_MS);
}

function lockVault() {
  if (unlockIdleTimer) {
    clearTimeout(unlockIdleTimer);
    unlockIdleTimer = null;
  }
  unlockedVaultPriv = null;
}

function isVaultUnlocked() {
  return unlockedVaultPriv !== null;
}

// Normalize per-user vault meta key in encrypted local storage
function vaultMetaKey(email) {
  return `vaultMeta_${(email || "default").toLowerCase()}`;
}
function pendingQueueKey(email) {
  return `vaultQueue_${(email || "default").toLowerCase()}`;
}

async function getVaultMeta(email) {
  return await getLocal(vaultMetaKey(email), null);
}

async function saveVaultMeta(email, meta) {
  await setLocal(vaultMetaKey(email), meta);
}

async function getPendingQueue(email) {
  return (await getLocal(pendingQueueKey(email), [])) || [];
}

async function savePendingQueue(email, queue) {
  await setLocal(pendingQueueKey(email), queue);
}

// Encrypt a session record strictly with the Vault Public Key (zero biometrics needed to save!)
async function encryptSessionEnvelope(publicBundle, sessionObj) {
  const ecdhPub = await crypto.subtle.importKey(
    "raw",
    fromB64(publicBundle.ecdhPub),
    { name: "ECDH", namedCurve: "P-384" },
    false,
    []
  );
  const ephemKp = await crypto.subtle.generateKey(
    { name: "ECDH", namedCurve: "P-384" },
    true,
    ["deriveBits"]
  );
  const ecdhBits = new Uint8Array(
    await crypto.subtle.deriveBits({ name: "ECDH", public: ecdhPub }, ephemKp.privateKey, 384)
  );
  const ephemPubRaw = new Uint8Array(await crypto.subtle.exportKey("raw", ephemKp.publicKey));

  let ikm = ecdhBits;
  let kemCt = null;
  let alg = "ECDH-P384+AES-256-GCM";

  if (publicBundle.alg === "ML-KEM-768+ECDH-P384+AES-256-GCM" && publicBundle.mlKemPub) {
    const mod = await loadMlKem();
    if (!mod || !mod.ml_kem768) {
      throw new Error("lib/ml-kem.bundle.js is required to encrypt under this post-quantum Vault key.");
    }
    const { cipherText, sharedSecret } = mod.ml_kem768.encapsulate(fromB64(publicBundle.mlKemPub));
    kemCt = toB64(cipherText);
    const combined = new Uint8Array(sharedSecret.length + ecdhBits.length);
    combined.set(sharedSecret, 0);
    combined.set(ecdhBits, sharedSecret.length);
    ikm = combined;
    alg = "ML-KEM-768+ECDH-P384+AES-256-GCM";
  }

  const salt = crypto.getRandomValues(new Uint8Array(32));
  const aesKey = await hkdfDeriveAesKey(ikm, salt, VAULT_AAD, ["encrypt"]);
  const plainBytes = encUtf8.encode(JSON.stringify(sessionObj));
  const wrapped = await aesGcmWrapBytes(aesKey, plainBytes, VAULT_AAD);

  return JSON.stringify({
    format: "secure-comm-vault-envelope",
    v: 1,
    alg,
    ephemPub: toB64(ephemPubRaw),
    kemCt,
    salt: toB64(salt),
    iv: wrapped.iv,
    ct: wrapped.ct
  });
}

// Decrypt a session envelope strictly using the unlocked Vault Private Key in RAM
async function decryptSessionEnvelope(rawJson) {
  if (!unlockedVaultPriv) {
    throw new Error("Vault is locked. Biometric unlock is required.");
  }
  const env = typeof rawJson === "string" ? JSON.parse(rawJson) : rawJson;
  if (!env || env.format !== "secure-comm-vault-envelope" || env.v !== 1) {
    throw new Error("Unrecognized encrypted session format.");
  }

  const ephemPub = await crypto.subtle.importKey(
    "raw",
    fromB64(env.ephemPub),
    { name: "ECDH", namedCurve: "P-384" },
    false,
    []
  );
  const ecdhBits = new Uint8Array(
    await crypto.subtle.deriveBits({ name: "ECDH", public: ephemPub }, unlockedVaultPriv.ecdhPrivCryptoKey, 384)
  );

  let ikm = ecdhBits;
  if (env.alg === "ML-KEM-768+ECDH-P384+AES-256-GCM") {
    const mod = await loadMlKem();
    if (!mod || !mod.ml_kem768 || !unlockedVaultPriv.mlKemSecretBytes) {
      throw new Error("Post-quantum Vault key or lib/ml-kem.bundle.js missing.");
    }
    const pqSecret = mod.ml_kem768.decapsulate(fromB64(env.kemCt), unlockedVaultPriv.mlKemSecretBytes);
    const combined = new Uint8Array(pqSecret.length + ecdhBits.length);
    combined.set(pqSecret, 0);
    combined.set(ecdhBits, pqSecret.length);
    ikm = combined;
  }

  const aesKey = await hkdfDeriveAesKey(ikm, fromB64(env.salt), VAULT_AAD, ["decrypt"]);
  const plainBytes = await aesGcmUnwrapBytes(aesKey, env.iv, env.ct, VAULT_AAD);
  return JSON.parse(decUtf8.decode(plainBytes));
}

function buildOpaqueFilename(sessionId, startIso) {
  const day = (startIso || new Date().toISOString()).slice(0, 10).replace(/-/g, "");
  const shortId = (sessionId || crypto.randomUUID()).replace(/[^a-zA-Z0-9]/g, "").slice(0, 10);
  return `session-${day}-${shortId}.scenc`;
}

// --- Public Vault API ---
export const Vault = {
  setLocal,
  getLocal,
  removeLocal,
  migratePlaintextLocalStorage,
  isVaultUnlocked,
  lockVault,
  resetIdleLockTimer,
  getVaultMeta,
  getPendingQueue,
  verifyBiometric,
  isPlatformBiometricAvailable,

  async hasExistingDriveKey(interactive = false) {
    const listRes = await sendBg({ type: "DRIVE_LIST_FILES", interactive });
    if (!listRes.ok) return { ok: false, error: listRes.error };
    const keyFile = (listRes.files || []).find(f => f.name === DRIVE_VAULT_KEY_FILENAME);
    return { ok: true, folderId: listRes.folderId, keyFile: keyFile || null };
  },

  // Set up a brand-new Vault (or import an existing Drive key file onto this device)
  async setupVault({ email, name, passphrase }) {
    // 1. Require live Google Drive authorization first
    const authRes = await sendBg({ type: "DRIVE_CHECK_AUTH", interactive: true });
    if (!authRes.ok) throw new Error(authRes.error || "Google Drive access denied.");

    const folderRes = await sendBg({ type: "DRIVE_ENSURE_FOLDER", interactive: true });
    if (!folderRes.ok) throw new Error(folderRes.error || "Could not access Google Drive folder.");
    const folderId = folderRes.folderId;

    // 2. Check if Drive already has a key file for this Gmail account
    const listRes = await sendBg({ type: "DRIVE_LIST_FILES", folderId, interactive: false });
    if (!listRes.ok) throw new Error(listRes.error || "Could not inspect Google Drive Vault folder.");
    const existingKeyFile = (listRes.files || []).find(f => f.name === DRIVE_VAULT_KEY_FILENAME);

    if (existingKeyFile) {
      // Import existing Vault key onto this machine using biometric registration + passphrase
      const dl = await sendBg({ type: "DRIVE_DOWNLOAD_FILE", fileId: existingKeyFile.id, interactive: false });
      if (!dl.ok) throw new Error(dl.error || "Could not download existing Drive Vault key.");
      const remoteKeyDoc = JSON.parse(dl.content);
      if (!remoteKeyDoc.passphraseWrap) {
        throw new Error("Existing Drive Vault key requires the original device's hardware biometric key.");
      }
      if (!passphrase || passphrase.length < 8) {
        throw new Error("An existing encrypted Vault was found on Google Drive. Enter your Vault passphrase (8+ chars) to unlock it on this device.");
      }
      const pwKey = await pbkdf2DeriveAesKey(passphrase, fromB64(remoteKeyDoc.passphraseWrap.salt));
      const privBytes = await aesGcmUnwrapBytes(
        pwKey,
        remoteKeyDoc.passphraseWrap.iv,
        remoteKeyDoc.passphraseWrap.ct,
        WRAP_AAD
      );
      const privBundle = JSON.parse(decUtf8.decode(privBytes));

      // Bind this device's biometrics when available; gracefully fall back to passphrase-only on legacy OS/Chrome
      const bio = await tryRegisterVaultBiometric(email, name);
      let prfWrap = null;
      if (bio.ok && bio.prfEnabled) {
        try {
          const prfRes = await withTimeout(verifyBiometric(bio.prfSalt), 20000, "Biometric PRF timed out.");
          if (prfRes.prfOut) {
            const prfAesKey = await hkdfDeriveAesKey(prfRes.prfOut, bio.prfSalt, WRAP_AAD, ["encrypt"]);
            const wrapped = await aesGcmWrapBytes(prfAesKey, privBytes, WRAP_AAD);
            prfWrap = { salt: toB64(bio.prfSalt), iv: wrapped.iv, ct: wrapped.ct };
          }
        } catch {
          prfWrap = null;
        }
      }

      const meta = {
        v: 1,
        email: email.toLowerCase(),
        folderId,
        driveKeyFileId: existingKeyFile.id,
        publicBundle: remoteKeyDoc.publicBundle,
        prfWrap,
        passphraseWrap: remoteKeyDoc.passphraseWrap,
        biometricBound: Boolean(bio.ok),
        mode: prfWrap ? "biometric-prf+passphrase" : bio.ok ? "biometric+passphrase" : "passphrase-only",
        createdAt: remoteKeyDoc.createdAt || new Date().toISOString()
      };
      await saveVaultMeta(email, meta);
      unlockedVaultPriv = await importVaultPrivateBundle(privBundle);
      return { meta, imported: true };
    }

    // 3. Create brand-new Vault keypair + bind biometrics when available (passphrase-only fallback for legacy OS)
    const bio = await tryRegisterVaultBiometric(email, name);
    const { publicBundle, privateBundle } = await generateVaultKeypair();
    const privBytes = encUtf8.encode(JSON.stringify(privateBundle));

    let prfWrap = null;
    if (bio.ok && bio.prfEnabled) {
      try {
        const prfRes = await withTimeout(verifyBiometric(bio.prfSalt), 20000, "Biometric PRF timed out.");
        if (prfRes.prfOut) {
          const prfAesKey = await hkdfDeriveAesKey(prfRes.prfOut, bio.prfSalt, WRAP_AAD, ["encrypt"]);
          const wrapped = await aesGcmWrapBytes(prfAesKey, privBytes, WRAP_AAD);
          prfWrap = { salt: toB64(bio.prfSalt), iv: wrapped.iv, ct: wrapped.ct };
        }
      } catch {
        prfWrap = null;
      }
    }

    let passphraseWrap = null;
    if (passphrase && passphrase.length >= 8) {
      const pwSalt = crypto.getRandomValues(new Uint8Array(32));
      const pwAesKey = await pbkdf2DeriveAesKey(passphrase, pwSalt);
      const wrapped = await aesGcmWrapBytes(pwAesKey, privBytes, WRAP_AAD);
      passphraseWrap = { salt: toB64(pwSalt), iv: wrapped.iv, ct: wrapped.ct, iters: PBKDF2_ITERS };
    }

    if (!prfWrap && !passphraseWrap) {
      const err = new Error("PASSPHRASE_REQUIRED");
      err.code = "PASSPHRASE_REQUIRED";
      throw err;
    }

    const remoteKeyDoc = {
      format: "secure-comm-vault-key",
      v: 1,
      alg: publicBundle.alg,
      publicBundle,
      passphraseWrap, // Strictly ciphertext (wrapped with PBKDF2-SHA256 600k), never plaintext private key
      createdAt: new Date().toISOString()
    };

    const up = await sendBg({
      type: "DRIVE_UPLOAD_FILE",
      folderId,
      name: DRIVE_VAULT_KEY_FILENAME,
      mimeType: "application/json",
      content: JSON.stringify(remoteKeyDoc),
      interactive: false
    });
    if (!up.ok) throw new Error(up.error || "Could not upload encrypted Vault key to Google Drive.");

    const meta = {
      v: 1,
      email: email.toLowerCase(),
      folderId,
      driveKeyFileId: up.file.id,
      publicBundle,
      prfWrap,
      passphraseWrap,
      biometricBound: Boolean(bio.ok),
      mode: prfWrap && passphraseWrap
        ? "biometric-prf+passphrase"
        : prfWrap
        ? "biometric-prf"
        : bio.ok
        ? "biometric+passphrase"
        : "passphrase-only",
      createdAt: remoteKeyDoc.createdAt
    };
    await saveVaultMeta(email, meta);
    unlockedVaultPriv = await importVaultPrivateBundle(privateBundle);
    await this.syncPendingToDrive(email, false);
    return { meta, imported: false };
  },

  // Unlock Vault with live biometrics when bound, or passphrase-only on legacy/non-biometric machines
  async unlockVault(email, passphrase = "", onAutoLock = null) {
    const meta = await getVaultMeta(email);
    if (!meta) throw new Error("Vault is not set up yet.");

    let privBytes = null;
    const isPassphraseOnly = meta.mode === "passphrase-only" || meta.biometricBound === false;

    if (!isPassphraseOnly && meta.prfWrap) {
      try {
        const bio = await withTimeout(verifyBiometric(fromB64(meta.prfWrap.salt)), 20000, "Biometric unlock timed out.");
        if (bio.prfOut) {
          const prfAesKey = await hkdfDeriveAesKey(bio.prfOut, fromB64(meta.prfWrap.salt), WRAP_AAD, ["decrypt"]);
          privBytes = await aesGcmUnwrapBytes(prfAesKey, meta.prfWrap.iv, meta.prfWrap.ct, WRAP_AAD);
        }
      } catch {
        // Fall back to passphrase below if configured
        privBytes = null;
      }
    } else if (!isPassphraseOnly) {
      try {
        await withTimeout(verifyBiometric(null), 20000, "Biometric verification timed out.");
      } catch (err) {
        if (!meta.passphraseWrap) throw err;
      }
    }

    if (!privBytes) {
      if (!meta.passphraseWrap) {
        throw new Error("Biometrics unavailable and no recovery passphrase configured.");
      }
      if (!passphrase) {
        const err = new Error("PASSPHRASE_REQUIRED");
        err.code = "PASSPHRASE_REQUIRED";
        throw err;
      }
      const pwKey = await pbkdf2DeriveAesKey(passphrase, fromB64(meta.passphraseWrap.salt));
      try {
        privBytes = await aesGcmUnwrapBytes(pwKey, meta.passphraseWrap.iv, meta.passphraseWrap.ct, WRAP_AAD);
      } catch {
        throw new Error("Incorrect Vault passphrase.");
      }
    }

    const privBundle = JSON.parse(decUtf8.decode(privBytes));
    unlockedVaultPriv = await importVaultPrivateBundle(privBundle);
    resetIdleLockTimer(onAutoLock);
    return meta;
  },

  // Encrypt session strictly under Vault Public Key and save to Drive (or offline encrypted queue)
  async saveSessionEncrypted(email, sessionObj) {
    const meta = await getVaultMeta(email);
    if (!meta || !meta.publicBundle) {
      return { ok: false, skipped: true, reason: "Vault not set up yet." };
    }
    const envelopeJson = await encryptSessionEnvelope(meta.publicBundle, sessionObj);
    const opaqueName = buildOpaqueFilename(sessionObj.sessionId, sessionObj.startIso);

    let queue = await getPendingQueue(email);
    const existingIdx = queue.findIndex(q => q.sessionId === sessionObj.sessionId);
    const existingDriveFileId = existingIdx >= 0 ? queue[existingIdx].driveFileId : sessionObj.driveFileId || null;

    // Attempt silent Google Drive upload immediately
    const up = await sendBg({
      type: "DRIVE_UPLOAD_FILE",
      folderId: meta.folderId,
      fileId: existingDriveFileId,
      name: opaqueName,
      mimeType: "application/octet-stream",
      content: envelopeJson,
      interactive: false
    });

    if (up.ok && up.file?.id) {
      if (existingIdx >= 0) {
        queue.splice(existingIdx, 1);
        await savePendingQueue(email, queue);
      }
      return { ok: true, synced: true, driveFileId: up.file.id, name: opaqueName };
    }

    // Offline or Drive token expired — retain strictly CIPHERTEXT envelope in encrypted local queue
    const entry = {
      sessionId: sessionObj.sessionId,
      driveFileId: existingDriveFileId,
      name: opaqueName,
      envelopeJson,
      updatedAt: new Date().toISOString()
    };
    if (existingIdx >= 0) queue[existingIdx] = entry;
    else queue.unshift(entry);
    queue = queue.slice(0, 100);
    await savePendingQueue(email, queue);
    return { ok: true, synced: false, queued: true, error: up.error };
  },

  async syncPendingToDrive(email, interactive = false) {
    const meta = await getVaultMeta(email);
    if (!meta) return { ok: false, uploaded: 0, remaining: 0, error: "Vault not set up." };
    const queue = await getPendingQueue(email);
    if (queue.length === 0) return { ok: true, uploaded: 0, remaining: 0 };

    let uploaded = 0;
    const remaining = [];
    for (const item of queue) {
      const up = await sendBg({
        type: "DRIVE_UPLOAD_FILE",
        folderId: meta.folderId,
        fileId: item.driveFileId || null,
        name: item.name,
        mimeType: "application/octet-stream",
        content: item.envelopeJson,
        interactive
      });
      if (up.ok) {
        uploaded++;
      } else {
        remaining.push(item);
      }
    }
    await savePendingQueue(email, remaining);
    return { ok: remaining.length === 0, uploaded, remaining: remaining.length };
  },

  async listAndDecryptSessions(email, interactive = false) {
    if (!unlockedVaultPriv) throw new Error("Vault is locked.");
    const meta = await getVaultMeta(email);
    if (!meta) throw new Error("Vault is not set up.");

    const sessionsById = new Map();
    let driveError = null;

    // 1. Download and decrypt .scenc files from Google Drive
    const listRes = await sendBg({ type: "DRIVE_LIST_FILES", folderId: meta.folderId, interactive });
    if (listRes.ok) {
      const scencFiles = (listRes.files || []).filter(f => f.name && f.name.endsWith(".scenc"));
      for (const f of scencFiles) {
        const dl = await sendBg({ type: "DRIVE_DOWNLOAD_FILE", fileId: f.id, interactive: false });
        if (!dl.ok) continue;
        try {
          const decoded = await decryptSessionEnvelope(dl.content);
          const id = decoded.sessionId || f.id;
          sessionsById.set(id, {
            ...decoded,
            source: "drive",
            driveFileId: f.id,
            opaqueName: f.name
          });
        } catch {
          // Skip files encrypted with a different key or corrupted
        }
      }
    } else {
      driveError = listRes.error;
    }

    // 2. Include unsynced locally queued ciphertext envelopes
    const queue = await getPendingQueue(email);
    for (const q of queue) {
      try {
        const decoded = await decryptSessionEnvelope(q.envelopeJson);
        const id = decoded.sessionId || q.sessionId;
        if (!sessionsById.has(id)) {
          sessionsById.set(id, {
            ...decoded,
            source: "queued",
            driveFileId: q.driveFileId || null,
            opaqueName: q.name
          });
        }
      } catch {}
    }

    const sessions = Array.from(sessionsById.values()).sort((a, b) =>
      String(b.startIso || b.startTime || "").localeCompare(String(a.startIso || a.startTime || ""))
    );
    return { sessions, driveError };
  },

  async deleteSession(email, session) {
    if (!unlockedVaultPriv) throw new Error("Vault is locked.");
    if (session.driveFileId) {
      const del = await sendBg({ type: "DRIVE_DELETE_FILE", fileId: session.driveFileId, interactive: true });
      if (!del.ok) throw new Error(del.error || "Could not delete encrypted file from Google Drive.");
    }
    const queue = await getPendingQueue(email);
    const filtered = queue.filter(q => q.sessionId !== session.sessionId);
    if (filtered.length !== queue.length) {
      await savePendingQueue(email, filtered);
    }
    return true;
  }
};

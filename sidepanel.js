import { CryptoLayer, CryptoEncoding } from "./crypto-hook.js";
import { Vault } from "./vault.js";
import { ErrorLogger } from "./error-logger.js";
import {
  DEFAULT_SIGNALING_URL,
  EXTENSION_VERSION,
  GITHUB_DOWNLOAD_URL,
  GITHUB_RELEASES_API,
  GITHUB_ISSUES_NEW_URL,
  DEVELOPER_REPORT_EMAIL,
  DEVELOPER_REPORT_ENDPOINT
} from "./config.js";

ErrorLogger.init();

const { toB64, fromB64 } = CryptoEncoding;
const encUtf8 = new TextEncoder();
const decUtf8 = new TextDecoder();

const FILE_CHUNK_SIZE = 16384; // 16 KB raw (~16.3 KB encrypted) — safe under typical SCTP maxMessageSize limits
const FILE_HASH_MAX_BYTES = 50 * 1024 * 1024; // SHA-256 pre-hash up to 50 MB (all chunks remain AES-GCM authenticated)
const DOWNLOAD_OPEN_MAX_BYTES = 250 * 1024 * 1024; // Use chrome.downloads Save-As up to 250 MB so double-click opens via OS default app
const DOWNLOAD_COMPLETE_TIMEOUT_MS = 10 * 60 * 1000; // 10 min safety timeout for OS Save-As dialog
const RISKY_OPEN_EXTENSIONS = /\.(exe|msi|bat|cmd|com|ps1|vbs|vbe|js|jse|wsf|wsh|hta|scr|pif|sh|bash|zsh|command|app|dmg|pkg|jar|py|rb|pl|lnk|url|reg)$/i;
const DC_HIGH_WATER = 512 * 1024;
const DC_LOW_WATER = 256 * 1024;

let ws = null, pc = null, dataChannel = null, localStream = null;
let intentionalWsClose = false;
let wsReconnectTimer = null;
let wsReconnectDelay = 1500;
let p2pHeartbeatTimer = null;
let p2pDisconnectTimer = null;
let lastPeerActivityTs = 0;
const P2P_PING_INTERVAL_MS = 4000;
const P2P_TIMEOUT_MS = 15000;

let currentUser = null, activePeerEmail = null;
let selectedContactChipEmail = null;
let pendingIceCandidates = [];
let signalQueue = Promise.resolve();
let dcMessageQueue = Promise.resolve();
let pcEpoch = 0;
let dcEpoch = 0;
let errorBannerDismissedThisSession = false;
let isMuted = false, videoEnabled = false;
let pendingConsent = null;
let typingTimer = null, remoteTypingTimer = null;
let permState = { micAllowed: false, camAllowed: false };
let hardwareState = { hasMic: false, hasCam: false };

let nicknames = {};
let callHistory = [];
let importedContacts = [];
let activeSessionId = null;
let activeSessionTranscript = null;
let vaultCheckpointTimer = null;
let vaultCheckpointDirty = false;
let activeDriveFileId = null;

// File transfer state
const outgoingBatches = new Map(); // batchId -> { files: Map<fileId, File>, cancelled, cardEl }
const incomingBatches = new Map(); // batchId -> { sender, files: Map<fileId, state>, dirHandle, cardEl }
let activeOutgoingSending = false;
let saveDialogQueue = Promise.resolve();
let pendingOpenConfirm = null; // { downloadId, fileName }

// Vault modal state
let unlockedSessions = [];
let viewedSession = null;

let fetchedContacts = [];
let selectedContactEmails = new Set();
let latestDownloadUrl = GITHUB_DOWNLOAD_URL;
let toastTimer = null;

const STUN_CONFIG = { iceServers: [{ urls: "stun:stun.l.google.com:19302" }] };
const $ = (id) => document.getElementById(id);

$("topVersion").textContent = `v${EXTENSION_VERSION}`;
$("aboutVersionText").textContent = `Version ${EXTENSION_VERSION}`;
$("serverUrl").value = DEFAULT_SIGNALING_URL;

const urlParams = new URLSearchParams(window.location.search);
const isStandaloneWindow = urlParams.get("mode") === "window";
const shouldAutoLogin = urlParams.get("autoLogin") === "1";

if (isStandaloneWindow) {
  document.body.classList.add("standalone-mode");
  document.title = "Secure Comm";
  $("popOutBtn").innerHTML = "&#8601; Dock";
  $("popOutBtn").title = "Dock back into Chrome Side Panel";
  const focusSelf = () => {
    window.focus();
    if (chrome.windows && chrome.windows.getCurrent) {
      chrome.windows.getCurrent((w) => {
        if (w && w.id) {
          chrome.windows.update(w.id, { focused: true }).catch?.(() => {});
        }
      });
    }
  };
  focusSelf();
  setTimeout(focusSelf, 200);
}

// Listen for encrypted bounds updates from background.js
chrome.runtime.onMessage.addListener((msg) => {
  if (msg.type === "SAVE_STANDALONE_BOUNDS" && msg.bounds) {
    Vault.setLocal("standaloneBounds", msg.bounds).catch(() => {});
  } else if (msg.type === "BG_ERROR_LOG" && msg.entry) {
    ErrorLogger.ingestRemote(msg.entry);
  }
});

// Auto-lock Vault whenever tab/panel becomes hidden
document.addEventListener("visibilitychange", () => {
  if (document.hidden && Vault.isVaultUnlocked()) {
    handleLockVault(true);
  }
});

// Initialize encrypted local storage & migrate any legacy plaintext entries immediately
const storageReadyPromise = (async () => {
  await Vault.migratePlaintextLocalStorage();
  const savedServerUrl = await Vault.getLocal("savedServerUrl", null);
  const isLegacyLocal =
    !savedServerUrl ||
    savedServerUrl === "ws://localhost:8080" ||
    savedServerUrl === "ws://10.0.1.200:8080";
  if (!isLegacyLocal) {
    $("serverUrl").value = savedServerUrl;
  } else {
    $("serverUrl").value = DEFAULT_SIGNALING_URL;
    await Vault.setLocal("savedServerUrl", DEFAULT_SIGNALING_URL);
  }
  const ps = await Vault.getLocal("permState", null);
  if (ps) permState = ps;
  const nn = await Vault.getLocal("nicknames", null);
  if (nn) nicknames = nn;
  const ch = await Vault.getLocal("callHistory", null);
  if (ch) callHistory = ch;
  const ic = await Vault.getLocal("importedContacts", null);
  if (ic) importedContacts = ic;

  await ErrorLogger.attachPersistence({
    load: (k, fb) => Vault.getLocal(k, fb),
    save: (k, v) => Vault.setLocal(k, v)
  });
  chrome.runtime.sendMessage({ type: "GET_BG_ERRORS" }, (res) => {
    if (res?.ok && Array.isArray(res.errors)) {
      res.errors.forEach(entry => ErrorLogger.ingestRemote(entry));
    }
  });

  // Auto-resume session when switching between Side Panel and Standalone Window
  const savedUser = await Vault.getLocal("savedUser", null);
  const autoResumeOnce = await Vault.getLocal("autoResumeOnce", false);
  if ((shouldAutoLogin || autoResumeOnce) && savedUser) {
    if (autoResumeOnce) await Vault.removeLocal("autoResumeOnce");
    currentUser = savedUser;
    enterApp();
  }
})();

async function handlePopOutOrDock() {
  await storageReadyPromise;
  const bounds = await Vault.getLocal("standaloneBounds", null);
  if (!isStandaloneWindow) {
    const wasLoggedIn = Boolean(currentUser);
    await terminateAllConnections(true);
    closeSignalingSocket();

    const targetUrl = chrome.runtime.getURL(`sidepanel.html?mode=window${wasLoggedIn ? "&autoLogin=1" : ""}`);
    try {
      const createOpts = {
        url: targetUrl,
        type: "popup",
        width: Math.max(360, bounds?.width || 440),
        height: Math.max(500, bounds?.height || 740),
        focused: true
      };
      if (
        typeof bounds?.left === "number" &&
        typeof bounds?.top === "number" &&
        bounds.left >= -2000 &&
        bounds.top >= -2000
      ) {
        createOpts.left = bounds.left;
        createOpts.top = bounds.top;
      }

      let win;
      try {
        win = await chrome.windows.create(createOpts);
      } catch {
        delete createOpts.left;
        delete createOpts.top;
        win = await chrome.windows.create(createOpts);
      }

      if (win && win.id) {
        chrome.runtime.sendMessage({ type: "REGISTER_STANDALONE_WINDOW", windowId: win.id }).catch?.(() => {});
        chrome.windows.update(win.id, { focused: true, drawAttention: true }).catch?.(() => {});
        setTimeout(() => window.close(), 60);
      } else {
        showToast("Could not open standalone window.");
      }
    } catch (err) {
      chrome.runtime.sendMessage({ type: "OPEN_STANDALONE_WINDOW", autoLogin: wasLoggedIn, bounds }, (res) => {
        if (res?.ok) {
          setTimeout(() => window.close(), 120);
        } else {
          showToast("Pop Out failed: " + (res?.error || err.message));
          addSystemMessage("Pop Out failed: " + (res?.error || err.message));
        }
      });
    }
  } else {
    const wasLoggedIn = Boolean(currentUser);
    if (wasLoggedIn) {
      await Vault.setLocal("autoResumeOnce", true);
    }
    await terminateAllConnections(true);
    closeSignalingSocket();
    try {
      const normalWin = await chrome.windows.getLastFocused({ windowTypes: ["normal"] });
      if (normalWin && chrome.sidePanel && chrome.sidePanel.open) {
        await chrome.sidePanel.open({ windowId: normalWin.id });
      }
    } catch {}
    window.close();
  }
}

$("popOutBtn").addEventListener("click", handlePopOutOrDock);

// --- Hardware Detection (Mic & Camera) ---
async function detectHardware() {
  try {
    if (!navigator.mediaDevices || !navigator.mediaDevices.enumerateDevices) {
      hardwareState = { hasMic: false, hasCam: false };
    } else {
      const devices = await navigator.mediaDevices.enumerateDevices();
      hardwareState.hasMic = devices.some(d => d.kind === "audioinput");
      hardwareState.hasCam = devices.some(d => d.kind === "videoinput");
    }
  } catch {
    hardwareState = { hasMic: false, hasCam: false };
  }

  if (!hardwareState.hasMic) permState.micAllowed = false;
  if (!hardwareState.hasCam) permState.camAllowed = false;

  if (!hardwareState.hasMic && !hardwareState.hasCam) {
    $("permBtn").title = "No microphone or camera detected on this device";
  } else {
    $("permBtn").title = "Manage Microphone & Camera access";
  }

  if (!hardwareState.hasCam) {
    $("camBtn").disabled = true;
    $("camBtn").title = "No camera detected on this machine";
  } else {
    $("camBtn").disabled = false;
    $("camBtn").title = "";
  }

  refreshPermModalUI();
}

detectHardware();
if (navigator.mediaDevices && navigator.mediaDevices.addEventListener) {
  navigator.mediaDevices.addEventListener("devicechange", detectHardware);
}

// --- Toast Notification ---
function showToast(msg, duration = 2600) {
  const el = $("toast");
  el.textContent = msg;
  el.classList.remove("hidden");
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => el.classList.add("hidden"), duration);
}

// --- 3-Line Scrollable Signaling Log ---
function addSystemMessage(text) {
  const log = $("signalLog");
  if (!log) return;
  const line = document.createElement("div");
  line.className = "sig-line";
  const ts = new Date().toLocaleTimeString([], { hour: "2-digit", minute: "2-digit", second: "2-digit" });
  line.textContent = `[${ts}] ${text}`;
  line.title = line.textContent;
  log.appendChild(line);
  log.scrollTop = log.scrollHeight;
  recordTranscriptEvent(text);
}

// --- Collapsible Menu Bar ---
$("menuToggleBtn").addEventListener("click", () => {
  $("menuBar").classList.toggle("hidden");
});

$("menuVaultBtn").addEventListener("click", () => {
  $("menuBar").classList.add("hidden");
  openSessionVaultModal();
});

$("menuAboutBtn").addEventListener("click", () => {
  $("menuBar").classList.add("hidden");
  $("aboutModal").classList.remove("hidden");
});
$("closeAboutModalBtn").addEventListener("click", () => $("aboutModal").classList.add("hidden"));

function compareVersions(a, b) {
  const pa = a.replace(/^v/i, "").split(".").map(Number);
  const pb = b.replace(/^v/i, "").split(".").map(Number);
  for (let i = 0; i < Math.max(pa.length, pb.length); i++) {
    const na = pa[i] || 0;
    const nb = pb[i] || 0;
    if (na > nb) return 1;
    if (na < nb) return -1;
  }
  return 0;
}

$("menuUpdatesBtn").addEventListener("click", async () => {
  $("menuBar").classList.add("hidden");
  $("updatesModal").classList.remove("hidden");
  $("updateActions").classList.add("hidden");
  $("updateStatusText").textContent = `Current version: v${EXTENSION_VERSION}. Checking GitHub for updates...`;

  try {
    const res = await fetch(GITHUB_RELEASES_API, {
      headers: { Accept: "application/vnd.github+json" }
    });
    if (!res.ok) throw new Error(`HTTP ${res.status}`);
    const data = await res.json();
    const release = Array.isArray(data) ? data.find(r => !r.draft) : data;
    if (!release) throw new Error("No published releases found");

    const remoteTag = (release.tag_name || "").replace(/^v/i, "");
    const preLabel = release.prerelease ? " (Pre-release)" : "";
    const zipAsset = (release.assets || []).find(a => a.name && a.name.endsWith(".zip"));
    latestDownloadUrl = zipAsset ? zipAsset.browser_download_url : (release.html_url || GITHUB_DOWNLOAD_URL);

    if (remoteTag && compareVersions(remoteTag, EXTENSION_VERSION) > 0) {
      $("updateStatusText").textContent =
        `Update available: v${remoteTag}${preLabel} (you have v${EXTENSION_VERSION}). Download the ZIP, replace your extension files, and click Reload.`;
      $("updateActions").classList.remove("hidden");
    } else {
      $("updateStatusText").textContent = `You are up to date (v${EXTENSION_VERSION}${preLabel}).`;
    }
  } catch {
    latestDownloadUrl = GITHUB_DOWNLOAD_URL;
    $("updateStatusText").textContent =
      `Current version: v${EXTENSION_VERSION}. Could not check automatically — you can open the GitHub Releases page to download the latest update.`;
    $("updateActions").classList.remove("hidden");
  }
});

$("downloadUpdateBtn").addEventListener("click", () => {
  chrome.tabs.create({ url: latestDownloadUrl });
});
$("reloadAfterUpdateBtn").addEventListener("click", () => forceReloadExtension());
$("closeUpdatesModalBtn").addEventListener("click", () => $("updatesModal").classList.add("hidden"));

$("menuShareBtn").addEventListener("click", async () => {
  $("menuBar").classList.add("hidden");
  try {
    await navigator.clipboard.writeText(GITHUB_DOWNLOAD_URL);
    showToast("Extension download link copied to clipboard!");
    addSystemMessage(`Download link copied to clipboard: ${GITHUB_DOWNLOAD_URL}`);
  } catch {
    showToast("Could not copy link automatically.");
    prompt("Copy extension download link:", GITHUB_DOWNLOAD_URL);
  }
});

$("menuQuitBtn").addEventListener("click", async () => {
  $("menuBar").classList.add("hidden");
  await terminateAllConnections(true);
  handleLockVault(true);
  if (ws) {
    try { ws.close(); } catch {}
    ws = null;
  }
  window.close();
});

// --- Helpers ---
function formatDateTime(date = new Date()) {
  return date.toLocaleString([], {
    year: "numeric",
    month: "2-digit",
    day: "2-digit",
    hour: "2-digit",
    minute: "2-digit",
    second: "2-digit"
  });
}

function formatBytes(bytes) {
  if (!bytes || bytes <= 0) return "0 B";
  const units = ["B", "KB", "MB", "GB"];
  let idx = 0;
  let val = bytes;
  while (val >= 1024 && idx < units.length - 1) {
    val /= 1024;
    idx++;
  }
  return `${val < 10 && idx > 0 ? val.toFixed(1) : Math.round(val)} ${units[idx]}`;
}

function sanitizeFileName(rawName) {
  const base = String(rawName || "file")
    .split(/[\\/]/).pop()
    .replace(/[\x00-\x1f<>:"|?*]/g, "_")
    .replace(/^\.+/, "")
    .trim();
  return base || "received-file";
}

function getDisplayName(email) {
  if (!email) return "";
  const key = email.toLowerCase();
  return nicknames[key] && nicknames[key].trim() ? nicknames[key].trim() : email;
}

function sendSignal(payload) {
  if (!ws || ws.readyState !== WebSocket.OPEN) {
    ErrorLogger.warn("SIGNAL", `Cannot send '${payload?.type || "unknown"}': WebSocket not open (state=${ws ? ws.readyState : "null"})`);
    return false;
  }
  try {
    ws.send(JSON.stringify(payload));
    return true;
  } catch (err) {
    ErrorLogger.capture("SIGNAL", `WebSocket send failed (${payload?.type || "unknown"})`, err);
    return false;
  }
}

async function computeSha256Hex(uint8OrBuffer) {
  const hash = await crypto.subtle.digest("SHA-256", uint8OrBuffer);
  return Array.from(new Uint8Array(hash))
    .map(b => b.toString(16).padStart(2, "0"))
    .join("");
}

// --- Encrypted Session Transcript Tracking & Google Drive Checkpointing ---
function recordTranscriptMessage(entry) {
  if (!activeSessionTranscript) return;
  activeSessionTranscript.messages.push(entry);
  vaultCheckpointDirty = true;
}

function recordTranscriptEdit(id, newText) {
  if (!activeSessionTranscript) return;
  const m = activeSessionTranscript.messages.find(x => x.id === id);
  if (m) {
    m.text = newText;
    m.edited = true;
    vaultCheckpointDirty = true;
  }
}

function recordTranscriptRecall(id) {
  if (!activeSessionTranscript) return;
  const m = activeSessionTranscript.messages.find(x => x.id === id);
  if (m) {
    m.text = "[Message recalled]";
    m.recalled = true;
    vaultCheckpointDirty = true;
  }
}

function recordTranscriptFile(entry) {
  if (!activeSessionTranscript) return;
  activeSessionTranscript.files.push({ ...entry, ts: formatDateTime(new Date()) });
  vaultCheckpointDirty = true;
}

function recordTranscriptEvent(text) {
  if (!activeSessionTranscript) return;
  activeSessionTranscript.events.push({ ts: formatDateTime(new Date()), text });
  vaultCheckpointDirty = true;
}

function startVaultCheckpointLoop() {
  stopVaultCheckpointLoop();
  vaultCheckpointTimer = setInterval(async () => {
    if (!vaultCheckpointDirty || !activeSessionTranscript || !currentUser?.email) return;
    vaultCheckpointDirty = false;
    try {
      const snapshot = {
        ...activeSessionTranscript,
        cryptoSuite: CryptoLayer.getSuite() || activeSessionTranscript.cryptoSuite,
        fingerprint: CryptoLayer.getFingerprint() || activeSessionTranscript.fingerprint,
        driveFileId: activeDriveFileId
      };
      const res = await Vault.saveSessionEncrypted(currentUser.email, snapshot);
      if (res.driveFileId) activeDriveFileId = res.driveFileId;
    } catch {
      vaultCheckpointDirty = true;
    }
  }, 30000);
}

function stopVaultCheckpointLoop() {
  if (vaultCheckpointTimer) {
    clearInterval(vaultCheckpointTimer);
    vaultCheckpointTimer = null;
  }
}

// --- History Persistence (Encrypted via Vault.setLocal) ---
async function persistHistory() {
  await Promise.all([
    Vault.setLocal("nicknames", nicknames),
    Vault.setLocal("callHistory", callHistory),
    Vault.setLocal("importedContacts", importedContacts)
  ]);
  renderHistoryChips();
}

async function startHistorySession(email, mode) {
  await closeAllOpenSessions();
  const id = crypto.randomUUID();
  const now = new Date();
  activeSessionId = id;
  activeDriveFileId = null;
  activeSessionTranscript = {
    sessionId: id,
    ownerEmail: currentUser?.email || "",
    peerEmail: email.toLowerCase(),
    peerName: getDisplayName(email),
    mode,
    cryptoSuite: CryptoLayer.getSuite() || "Pending",
    fingerprint: CryptoLayer.getFingerprint() || "",
    startIso: now.toISOString(),
    startTime: formatDateTime(now),
    endIso: null,
    endTime: null,
    messages: [],
    files: [],
    events: [{ ts: formatDateTime(now), text: `Secure session opened (${mode})` }]
  };
  vaultCheckpointDirty = true;
  startVaultCheckpointLoop();

  callHistory.unshift({
    id,
    email: email.toLowerCase(),
    mode,
    startTime: formatDateTime(now),
    endTime: null
  });
  callHistory = callHistory.slice(0, 100);
  $("disconnectBtn").classList.remove("hidden");
  await persistHistory();
}

async function upgradeActiveSessionMode(newMode) {
  if (!activeSessionId) return;
  const entry = callHistory.find(h => h.id === activeSessionId);
  if (entry && entry.endTime === null) {
    entry.mode = newMode;
    if (activeSessionTranscript) {
      activeSessionTranscript.mode = newMode;
      vaultCheckpointDirty = true;
    }
    await persistHistory();
  }
}

async function closeAllOpenSessions() {
  stopVaultCheckpointLoop();
  const now = new Date();
  const nowStr = formatDateTime(now);

  let changed = false;
  callHistory.forEach(entry => {
    if (entry.endTime === null) {
      entry.endTime = nowStr;
      changed = true;
    }
  });

  // Final encrypted save of the session transcript to Google Drive Vault (pure public-key encryption)
  if (activeSessionTranscript && currentUser?.email) {
    const finalTranscript = {
      ...activeSessionTranscript,
      endIso: now.toISOString(),
      endTime: nowStr,
      driveFileId: activeDriveFileId
    };
    activeSessionTranscript = null;
    activeDriveFileId = null;
    vaultCheckpointDirty = false;
    try {
      const saveRes = await Vault.saveSessionEncrypted(currentUser.email, finalTranscript);
      if (saveRes.ok && saveRes.synced) {
        addSystemMessage("Session encrypted & saved to Google Drive Vault.");
      } else if (saveRes.ok && saveRes.queued) {
        addSystemMessage("Session encrypted & queued locally for Google Drive sync.");
      }
    } catch {
      // Do not block teardown if Drive is unreachable
    }
  }

  activeSessionId = null;
  $("disconnectBtn").classList.add("hidden");
  if (changed) {
    await persistHistory();
  }
}

async function renameContact(email) {
  const key = email.toLowerCase();
  const current = nicknames[key] || "";
  const input = prompt(`Enter nickname or real name for ${email} (leave blank to use email):`, current);
  if (input === null) return;
  if (input.trim() === "") {
    delete nicknames[key];
  } else {
    nicknames[key] = input.trim();
  }
  await persistHistory();
}

// Contact chip click now ONLY selects the contact into #peerEmailInput — never sends a connect request
function renderHistoryChips() {
  const container = $("recentContacts");
  container.innerHTML = "";

  const seen = new Set();
  const orderedEmails = [];
  callHistory.forEach(h => {
    if (!seen.has(h.email)) {
      seen.add(h.email);
      orderedEmails.push(h.email);
    }
  });
  importedContacts.forEach(email => {
    if (!seen.has(email)) {
      seen.add(email);
      orderedEmails.push(email);
    }
  });
  Object.keys(nicknames).forEach(email => {
    if (!seen.has(email)) {
      seen.add(email);
      orderedEmails.push(email);
    }
  });

  if (orderedEmails.length === 0) {
    container.innerHTML = '<span class="status-text" style="font-size:11px;">No contacts yet — click Import Contacts or enter a Gmail address.</span>';
    return;
  }

  orderedEmails.forEach(email => {
    const chip = document.createElement("span");
    const connected = isPeerConnected(email);
    const selected = selectedContactChipEmail && selectedContactChipEmail.toLowerCase() === email.toLowerCase();
    chip.className = connected ? "chip connected" : selected ? "chip selected" : "chip";

    if (connected) {
      const dot = document.createElement("span");
      dot.className = "chip-dot";
      chip.appendChild(dot);
    }

    const nameSpan = document.createElement("span");
    nameSpan.className = "chip-name";
    nameSpan.textContent = getDisplayName(email);
    nameSpan.title = connected
      ? `Connected to ${email}`
      : `${email} — Click to select (then press Connect or Call)`;
    nameSpan.onclick = () => {
      selectedContactChipEmail = email;
      $("peerEmailInput").value = email;
      $("peerEmailInput").focus();
      renderHistoryChips();
      showToast(`Selected ${getDisplayName(email)} — click Connect or Call`);
    };

    const editBtn = document.createElement("button");
    editBtn.className = "chip-edit";
    editBtn.innerHTML = "&#9998;";
    editBtn.title = `Set nickname / real name for ${email}`;
    editBtn.onclick = (e) => {
      e.stopPropagation();
      renameContact(email);
    };

    chip.append(nameSpan, editBtn);
    container.appendChild(chip);
  });
}

// --- Biometric-Gated Encrypted Google Drive Session Vault UI ---
function handleLockVault(silent = false) {
  Vault.lockVault();
  unlockedSessions = [];
  viewedSession = null;
  if ($("callHistoryList")) $("callHistoryList").innerHTML = "";
  if ($("vaultViewerBody")) $("vaultViewerBody").innerHTML = "";
  if ($("vaultUnlockPassphrase")) $("vaultUnlockPassphrase").value = "";
  if (!silent && !$("historyModal").classList.contains("hidden")) {
    showVaultLockedView();
  }
}

function hideAllVaultSteps() {
  $("vaultSetupStep").classList.add("hidden");
  $("vaultLockedStep").classList.add("hidden");
  $("vaultUnlockedStep").classList.add("hidden");
  $("vaultViewerStep").classList.add("hidden");
  $("vaultLockBtn").classList.add("hidden");
}

async function showVaultLockedView() {
  hideAllVaultSteps();
  const meta = currentUser?.email ? await Vault.getVaultMeta(currentUser.email) : null;
  const queue = currentUser?.email ? await Vault.getPendingQueue(currentUser.email) : [];
  $("vaultUnlockError").classList.add("hidden");

  if (!meta) {
    $("vaultSetupError").classList.add("hidden");
    $("vaultSetupPassphrase").value = "";
    $("vaultSetupPassphrase2").value = "";
    $("vaultSetupStep").classList.remove("hidden");
    return;
  }

  $("vaultLockedSummary").textContent =
    `Encrypted sessions are backed up to your Google Drive (${meta.publicBundle.alg}). ` +
    `Biometric verification is required to unlock, view, or export.` +
    (queue.length > 0 ? ` (${queue.length} queued locally for upload.)` : "");

  if (meta.prfWrap) {
    $("vaultUnlockPassphrase").classList.add("hidden");
  } else {
    $("vaultUnlockPassphrase").classList.remove("hidden");
  }
  $("vaultLockedStep").classList.remove("hidden");
}

async function openSessionVaultModal() {
  if (!currentUser?.email) return showToast("Sign in first to open your Session Vault.");
  $("historyModal").classList.remove("hidden");
  handleLockVault(true); // Always require fresh biometrics when opening Vault
  await showVaultLockedView();
}

$("openLogBtn").addEventListener("click", openSessionVaultModal);

$("closeHistoryModalBtn").addEventListener("click", () => {
  handleLockVault(true);
  $("historyModal").classList.add("hidden");
});

$("vaultLockBtn").addEventListener("click", () => {
  handleLockVault(false);
  showToast("Session Vault locked.");
});

$("vaultSetupBtn").addEventListener("click", async () => {
  const errEl = $("vaultSetupError");
  errEl.classList.add("hidden");
  const pw1 = $("vaultSetupPassphrase").value;
  const pw2 = $("vaultSetupPassphrase2").value;

  if (pw1 || pw2) {
    if (pw1.length < 8) {
      errEl.textContent = "Passphrase must be at least 8 characters.";
      errEl.classList.remove("hidden");
      return;
    }
    if (pw1 !== pw2) {
      errEl.textContent = "Passphrases do not match.";
      errEl.classList.remove("hidden");
      return;
    }
  }

  $("vaultSetupBtn").disabled = true;
  $("vaultSetupBtn").textContent = "Setting up encrypted Vault...";
  try {
    const res = await Vault.setupVault({
      email: currentUser.email,
      name: currentUser.name,
      passphrase: pw1
    });
    $("vaultSetupPassphrase").value = "";
    $("vaultSetupPassphrase2").value = "";
    showToast(res.imported ? "Existing Drive Vault imported & locked to biometrics!" : "Google Drive Vault enabled!");
    await loadAndRenderUnlockedVault(true);
  } catch (err) {
    if (err.code === "PASSPHRASE_REQUIRED") {
      errEl.textContent = "Your authenticator does not expose hardware PRF keys. Enter a Vault passphrase (8+ chars) above to wrap your private key.";
    } else {
      errEl.textContent = err.message + " (If Drive API is disabled, enable Google Drive API in Google Cloud Console.)";
    }
    errEl.classList.remove("hidden");
  } finally {
    $("vaultSetupBtn").disabled = false;
    $("vaultSetupBtn").textContent = "Enable Google Drive & Set Up Vault";
  }
});

$("vaultUnlockBtn").addEventListener("click", async () => {
  const errEl = $("vaultUnlockError");
  errEl.classList.add("hidden");
  const pw = $("vaultUnlockPassphrase").value;

  $("vaultUnlockBtn").disabled = true;
  $("vaultUnlockBtn").textContent = "Verifying biometrics...";
  try {
    await Vault.unlockVault(currentUser.email, pw, () => {
      if (!$("historyModal").classList.contains("hidden")) {
        showVaultLockedView();
        showToast("Session Vault auto-locked after inactivity.");
      }
    });
    $("vaultUnlockPassphrase").value = "";
    await loadAndRenderUnlockedVault(false);
  } catch (err) {
    if (err.code === "PASSPHRASE_REQUIRED") {
      $("vaultUnlockPassphrase").classList.remove("hidden");
      errEl.textContent = "Enter your Vault passphrase below and click Unlock with Biometrics.";
    } else {
      errEl.textContent = err.message;
    }
    errEl.classList.remove("hidden");
  } finally {
    $("vaultUnlockBtn").disabled = false;
    $("vaultUnlockBtn").textContent = "Unlock with Biometrics";
  }
});

async function runDriveSyncButton(btn) {
  if (!currentUser?.email) return;
  const orig = btn.textContent;
  btn.disabled = true;
  btn.textContent = "Syncing...";
  try {
    const res = await Vault.syncPendingToDrive(currentUser.email, true);
    if (res.uploaded > 0) {
      showToast(`Uploaded ${res.uploaded} encrypted session(s) to Google Drive.`);
    } else if (res.remaining > 0) {
      showToast(`${res.remaining} encrypted session(s) still queued.`);
    } else {
      showToast("Google Drive Vault is up to date.");
    }
    if (Vault.isVaultUnlocked()) {
      await loadAndRenderUnlockedVault(false);
    } else {
      await showVaultLockedView();
    }
  } finally {
    btn.disabled = false;
    btn.textContent = orig;
  }
}

$("vaultSyncBtn").addEventListener("click", () => runDriveSyncButton($("vaultSyncBtn")));
$("vaultSyncUnlockedBtn").addEventListener("click", () => runDriveSyncButton($("vaultSyncUnlockedBtn")));

async function loadAndRenderUnlockedVault(interactiveDrive) {
  hideAllVaultSteps();
  $("vaultUnlockedStep").classList.remove("hidden");
  $("vaultLockBtn").classList.remove("hidden");
  $("vaultErrorBanner").classList.add("hidden");
  $("callHistoryList").innerHTML = '<div class="status-text">Decrypting sessions from Google Drive...</div>';

  Vault.resetIdleLockTimer(() => {
    if (!$("historyModal").classList.contains("hidden")) {
      showVaultLockedView();
      showToast("Session Vault auto-locked.");
    }
  });

  try {
    const { sessions, driveError } = await Vault.listAndDecryptSessions(currentUser.email, interactiveDrive);
    unlockedSessions = sessions;
    if (driveError) {
      $("vaultErrorBanner").textContent = `Drive sync warning: ${driveError}`;
      $("vaultErrorBanner").classList.remove("hidden");
    }
    renderUnlockedSessionList();
  } catch (err) {
    $("callHistoryList").innerHTML = "";
    $("vaultErrorBanner").textContent = err.message;
    $("vaultErrorBanner").classList.remove("hidden");
  }
}

function renderUnlockedSessionList() {
  const list = $("callHistoryList");
  list.innerHTML = "";
  $("vaultUnlockedStatus").textContent = `Unlocked • ${unlockedSessions.length} session(s) (auto-locks in 2 min)`;

  if (unlockedSessions.length === 0) {
    list.innerHTML = '<div class="status-text">No archived encrypted sessions found yet. Completed sessions are automatically encrypted and uploaded to your Google Drive.</div>';
    return;
  }

  unlockedSessions.forEach((s) => {
    const div = document.createElement("div");
    div.className = "log-item vault-session-card";
    const peerLabel = s.peerName && s.peerName !== s.peerEmail ? `${s.peerName} (${s.peerEmail})` : (s.peerEmail || "Unknown");
    const msgCount = Array.isArray(s.messages) ? s.messages.length : 0;
    const fileCount = Array.isArray(s.files) ? s.files.length : 0;
    const srcBadge = s.source === "drive" ? "☁️ Drive" : "⏳ Queued";

    const top = document.createElement("div");
    top.className = "log-top";
    const peerEl = document.createElement("span");
    peerEl.className = "log-peer";
    peerEl.textContent = peerLabel;
    const modeEl = document.createElement("span");
    modeEl.className = "log-sub";
    modeEl.textContent = `${s.mode || "Chat"} • ${srcBadge}`;
    top.append(peerEl, modeEl);

    const timeEl = document.createElement("div");
    timeEl.className = "log-sub";
    timeEl.textContent = `${s.startTime || s.startIso || ""} → ${s.endTime || "open"}`;

    const statsEl = document.createElement("div");
    statsEl.className = "log-sub";
    statsEl.textContent = `${msgCount} message(s) • ${fileCount} file event(s) • ${s.cryptoSuite || "Encrypted"}`;

    div.append(top, timeEl, statsEl);
    div.onclick = () => openDecryptedSessionViewer(s);
    list.appendChild(div);
  });
}

async function openDecryptedSessionViewer(session) {
  // Require fresh biometric presence check before viewing transcript
  try {
    await Vault.verifyBiometric(null);
  } catch (err) {
    showToast("Biometric verification required to view session.");
    return;
  }
  Vault.resetIdleLockTimer(() => {
    if (!$("historyModal").classList.contains("hidden")) {
      showVaultLockedView();
    }
  });

  viewedSession = session;
  hideAllVaultSteps();
  $("vaultViewerStep").classList.remove("hidden");
  $("vaultLockBtn").classList.remove("hidden");

  $("vaultViewerMeta").textContent =
    `Peer: ${session.peerEmail} | Mode: ${session.mode || "Chat"} | ` +
    `${session.startTime || ""} – ${session.endTime || "active"} | ` +
    `Cipher: ${session.cryptoSuite || "AES-256-GCM"}` +
    (session.fingerprint ? ` | FP: ${session.fingerprint}` : "");

  const body = $("vaultViewerBody");
  body.innerHTML = "";

  const entries = [];
  (session.messages || []).forEach(m => entries.push({ kind: "msg", ...m }));
  (session.files || []).forEach(f => entries.push({ kind: "file", ...f }));

  if (entries.length === 0) {
    body.innerHTML = '<div class="status-text">No chat messages or files recorded in this session.</div>';
  } else {
    entries.forEach(item => {
      const line = document.createElement("div");
      if (item.kind === "file") {
        line.className = "vault-msg-line file";
        line.textContent = `[${item.ts || ""}] File (${item.direction}): ${item.summary || ""}`;
      } else {
        line.className = `vault-msg-line ${item.isMe ? "me" : "peer"}`;
        const who = item.isMe ? "You" : (item.sender || session.peerEmail);
        const suffix = item.edited ? " (edited)" : "";
        line.textContent = `[${item.ts || ""}] ${who}: ${item.text}${suffix}`;
      }
      body.appendChild(line);
    });
  }
}

$("vaultBackBtn").addEventListener("click", () => {
  viewedSession = null;
  hideAllVaultSteps();
  $("vaultUnlockedStep").classList.remove("hidden");
  $("vaultLockBtn").classList.remove("hidden");
  renderUnlockedSessionList();
});

async function exportJsonWithBiometrics(payload, filename) {
  try {
    await Vault.verifyBiometric(null);
  } catch {
    showToast("Biometric verification required to export data.");
    return;
  }
  const blob = new Blob([JSON.stringify(payload, null, 2)], { type: "application/json" });
  const url = URL.createObjectURL(blob);
  const a = document.createElement("a");
  a.href = url;
  a.download = filename;
  a.click();
  setTimeout(() => URL.revokeObjectURL(url), 5000);
  showToast(`Exported ${filename}`);
}

$("exportHistoryBtn").addEventListener("click", async () => {
  if (!Vault.isVaultUnlocked()) return showToast("Unlock Vault with biometrics first.");
  await exportJsonWithBiometrics(
    { exportedAt: new Date().toISOString(), account: currentUser?.email, sessions: unlockedSessions },
    "secure-comm-sessions-export.json"
  );
});

$("vaultExportOneBtn").addEventListener("click", async () => {
  if (!viewedSession || !Vault.isVaultUnlocked()) return;
  await exportJsonWithBiometrics(
    viewedSession,
    `secure-comm-session-${(viewedSession.sessionId || "export").slice(0, 8)}.json`
  );
});

$("vaultDeleteOneBtn").addEventListener("click", async () => {
  if (!viewedSession || !Vault.isVaultUnlocked()) return;
  try {
    await Vault.verifyBiometric(null);
    await Vault.deleteSession(currentUser.email, viewedSession);
    unlockedSessions = unlockedSessions.filter(s => s.sessionId !== viewedSession.sessionId);
    viewedSession = null;
    hideAllVaultSteps();
    $("vaultUnlockedStep").classList.remove("hidden");
    $("vaultLockBtn").classList.remove("hidden");
    renderUnlockedSessionList();
    showToast("Encrypted session deleted from Drive Vault.");
  } catch (err) {
    showToast("Delete failed: " + err.message);
  }
});

// --- PQC Security Indicator & Active Peer Banner ---
function isPeerConnected(email) {
  if (!email || !activePeerEmail) return false;
  const channelOrMediaUp =
    (dataChannel && dataChannel.readyState === "open") ||
    (pc && pc.connectionState === "connected");
  return (
    email.toLowerCase() === activePeerEmail.toLowerCase() &&
    CryptoLayer.isReady() &&
    channelOrMediaUp
  );
}

function updateActiveConnectionBanner() {
  const banner = $("activePeerBanner");
  const textEl = $("activePeerText");
  const suiteEl = $("activePeerSuite");
  const attachBtn = $("attachFileBtn");
  if (!banner) return;

  const connected = Boolean(activePeerEmail && isPeerConnected(activePeerEmail));
  if (attachBtn) attachBtn.disabled = !connected;

  if (connected) {
    const display = getDisplayName(activePeerEmail);
    const label =
      display.toLowerCase() !== activePeerEmail.toLowerCase()
        ? `${display} (${activePeerEmail})`
        : activePeerEmail;
    textEl.textContent = `Connected to ${label}`;
    textEl.title = `Secure connection active with ${label}`;
    const suite = CryptoLayer.getSuite() || "Secured";
    suiteEl.textContent = suite.split(" ")[0];
    banner.classList.remove("hidden");

    if (activeSessionTranscript) {
      activeSessionTranscript.cryptoSuite = CryptoLayer.getSuite();
      activeSessionTranscript.fingerprint = CryptoLayer.getFingerprint();
    }
  } else {
    banner.classList.add("hidden");
  }
  renderHistoryChips();
}

function updatePqcIndicator(peerAuthenticated) {
  const el = $("pqcStatusIndicator");
  const label = $("pqcStatusLabel");
  if (currentUser && peerAuthenticated && CryptoLayer.isReady()) {
    el.classList.add("secured");
    label.textContent = "secured";
  } else {
    el.classList.remove("secured");
    label.textContent = "unsecured";
  }
  updateActiveConnectionBanner();
}

$("pqcStatusIndicator").addEventListener("click", () => {
  if (CryptoLayer.isReady()) {
    addSystemMessage(`${CryptoLayer.getSuite()} active. Fingerprint (${getDisplayName(activePeerEmail)}): ${CryptoLayer.getFingerprint()}`);
  } else {
    addSystemMessage("Connection is unsecured. Connect to an authenticated peer first.");
  }
});

// --- Chat Rendering ---
function addChatMessage({ id, sender, text, isMe }) {
  const wrap = document.createElement("div");
  wrap.className = `msg-wrap ${isMe ? "me" : "peer"}`;
  wrap.dataset.msgId = id;

  const senderEl = document.createElement("div");
  senderEl.className = "msg-sender";
  senderEl.textContent = isMe ? "You" : getDisplayName(sender);

  const bubble = document.createElement("div");
  bubble.className = "msg";
  bubble.textContent = text;

  const footer = document.createElement("div");
  footer.className = "msg-footer";

  const time = document.createElement("span");
  time.textContent = new Date().toLocaleTimeString([], { hour: "2-digit", minute: "2-digit" });
  footer.appendChild(time);

  if (isMe) {
    const actions = document.createElement("span");
    actions.className = "msg-actions";

    const editBtn = document.createElement("button");
    editBtn.className = "msg-action-link";
    editBtn.textContent = "Edit";
    editBtn.onclick = () => editMessage(id);

    const recallBtn = document.createElement("button");
    recallBtn.className = "msg-action-link";
    recallBtn.textContent = "Recall";
    recallBtn.onclick = () => recallMessage(id);

    actions.append(editBtn, recallBtn);
    footer.appendChild(actions);
  }

  wrap.append(senderEl, bubble, footer);
  $("chatLog").appendChild(wrap);
  $("chatLog").scrollTop = $("chatLog").scrollHeight;
}

function applyMessageEdit(id, newText) {
  const wrap = document.querySelector(`.msg-wrap[data-msg-id="${id}"]`);
  if (!wrap) return;
  const msgEl = wrap.querySelector(".msg");
  if (msgEl) msgEl.textContent = `${newText} (edited)`;
  recordTranscriptEdit(id, newText);
}

function applyMessageRecall(id) {
  const wrap = document.querySelector(`.msg-wrap[data-msg-id="${id}"]`);
  if (!wrap) return;
  const bubble = wrap.querySelector(".msg");
  if (bubble) {
    bubble.textContent = "Message recalled";
    bubble.classList.add("recalled");
  }
  const actions = wrap.querySelector(".msg-actions");
  if (actions) actions.remove();
  recordTranscriptRecall(id);
}

async function editMessage(id) {
  const wrap = document.querySelector(`.msg-wrap[data-msg-id="${id}"]`);
  if (!wrap || !dataChannel || dataChannel.readyState !== "open" || !CryptoLayer.isReady()) return;
  const current = wrap.querySelector(".msg").textContent.replace(/ \(edited\)$/, "");
  const updated = prompt("Edit message:", current);
  if (!updated || updated.trim() === "" || updated === current) return;
  try {
    const payload = JSON.stringify({ kind: "edit", id, text: updated.trim() });
    dataChannel.send(await CryptoLayer.encryptText(payload));
    applyMessageEdit(id, updated.trim());
  } catch (err) {
    addSystemMessage("Edit failed: " + err.message);
  }
}

async function recallMessage(id) {
  if (!dataChannel || dataChannel.readyState !== "open" || !CryptoLayer.isReady()) return;
  try {
    const payload = JSON.stringify({ kind: "recall", id });
    dataChannel.send(await CryptoLayer.encryptText(payload));
    applyMessageRecall(id);
  } catch (err) {
    addSystemMessage("Recall failed: " + err.message);
  }
}

// --- Encrypted Multi-File Transfer (All Types, Receiver Consent & Save Location Prompt) ---
function createFileCard({ batchId, sender, files, isMe, totalSize }) {
  const wrap = document.createElement("div");
  wrap.className = `msg-wrap ${isMe ? "me" : "peer"}`;
  wrap.dataset.batchId = batchId;

  const senderEl = document.createElement("div");
  senderEl.className = "msg-sender";
  senderEl.textContent = isMe ? "You" : getDisplayName(sender);

  const card = document.createElement("div");
  card.className = "file-card";

  const title = document.createElement("div");
  title.className = "file-card-title";
  const label = document.createElement("span");
  label.textContent = files.length === 1 ? "Encrypted File" : `Encrypted Files (${files.length})`;
  const sizeBadge = document.createElement("span");
  sizeBadge.className = "file-item-size";
  sizeBadge.textContent = formatBytes(totalSize);
  title.append(label, sizeBadge);

  const list = document.createElement("div");
  list.className = "file-card-list";
  const rowEls = new Map();
  files.forEach(f => {
    const row = document.createElement("div");
    row.className = "file-item-row";
    const nameEl = document.createElement("span");
    nameEl.className = "file-item-name";
    nameEl.textContent = f.name;
    nameEl.title = `${f.name} (${f.type || "binary"})`;
    const metaEl = document.createElement("span");
    metaEl.className = "file-item-meta";
    const szEl = document.createElement("span");
    szEl.className = "file-item-size";
    szEl.textContent = formatBytes(f.size);
    metaEl.appendChild(szEl);
    row.append(nameEl, metaEl);
    list.appendChild(row);
    if (f.fileId) {
      rowEls.set(f.fileId, { row, nameEl, metaEl, szEl });
    }
  });

  const track = document.createElement("div");
  track.className = "file-progress-track hidden";
  const fill = document.createElement("div");
  fill.className = "file-progress-fill";
  track.appendChild(fill);

  const statusEl = document.createElement("div");
  statusEl.className = "file-card-status";
  statusEl.textContent = isMe ? "Waiting for peer to accept..." : "Accept to choose save location";

  const actionsEl = document.createElement("div");
  actionsEl.className = "file-card-actions";

  card.append(title, list, track, statusEl, actionsEl);
  wrap.append(senderEl, card);
  $("chatLog").appendChild(wrap);
  $("chatLog").scrollTop = $("chatLog").scrollHeight;

  return { wrap, track, fill, statusEl, actionsEl, rowEls };
}

async function sendEncryptedControl(obj) {
  if (!dataChannel || dataChannel.readyState !== "open" || !CryptoLayer.isReady()) {
    throw new Error("Encrypted channel is not open.");
  }
  const encrypted = await CryptoLayer.encryptText(JSON.stringify(obj));
  dataChannel.send(encrypted);
}

async function waitForBufferDrain(dc) {
  while (dc && dc.readyState === "open" && dc.bufferedAmount > DC_HIGH_WATER) {
    await new Promise((resolve) => {
      const done = () => {
        dc.removeEventListener("bufferedamountlow", done);
        clearTimeout(t);
        resolve();
      };
      dc.addEventListener("bufferedamountlow", done, { once: true });
      const t = setTimeout(done, 120);
    });
  }
}

async function handleSelectedFilesToSend(fileList) {
  if (!fileList || fileList.length === 0) return;
  if (!dataChannel || dataChannel.readyState !== "open" || !CryptoLayer.isReady()) {
    showToast("Connect to a peer first before sending files.");
    return;
  }

  const filesArr = Array.from(fileList);
  const batchId = crypto.randomUUID();
  const filesMap = new Map();
  const offerFiles = [];
  let totalSize = 0;

  for (const file of filesArr) {
    const fileId = crypto.randomUUID();
    const safeName = sanitizeFileName(file.name);
    let sha256 = null;
    if (file.size <= FILE_HASH_MAX_BYTES) {
      try {
        sha256 = await computeSha256Hex(await file.arrayBuffer());
      } catch {}
    }
    totalSize += file.size;
    filesMap.set(fileId, { file, name: safeName, size: file.size, type: file.type || "application/octet-stream", sha256 });
    offerFiles.push({ fileId, name: safeName, size: file.size, type: file.type || "application/octet-stream", sha256 });
  }

  const ui = createFileCard({ batchId, sender: currentUser.email, files: offerFiles, isMe: true, totalSize });
  const cancelBtn = document.createElement("button");
  cancelBtn.className = "danger icon-btn";
  cancelBtn.textContent = "Cancel";
  cancelBtn.onclick = async () => {
    const b = outgoingBatches.get(batchId);
    if (b) b.cancelled = true;
    ui.actionsEl.innerHTML = "";
    ui.statusEl.textContent = "Cancelled";
    try { await sendEncryptedControl({ kind: "file-cancel", batchId }); } catch {}
    outgoingBatches.delete(batchId);
  };
  ui.actionsEl.appendChild(cancelBtn);

  outgoingBatches.set(batchId, { files: filesMap, offerFiles, totalSize, cancelled: false, ui });

  try {
    await sendEncryptedControl({
      kind: "file-offer",
      batchId,
      sender: currentUser.email,
      files: offerFiles,
      totalSize
    });
    recordTranscriptFile({
      direction: "outgoing-offer",
      summary: `${offerFiles.map(f => `${f.name} (${formatBytes(f.size)})`).join(", ")}`
    });
  } catch (err) {
    ui.statusEl.textContent = "Failed to send offer: " + err.message;
    ui.actionsEl.innerHTML = "";
    outgoingBatches.delete(batchId);
  }
}

async function sendAcceptedOutgoingBatch(batchId) {
  const batch = outgoingBatches.get(batchId);
  if (!batch || batch.cancelled) return;
  const localDc = dataChannel;
  const localPc = pc;
  const { ui, files, totalSize } = batch;
  if (!localDc || localDc.readyState !== "open" || !CryptoLayer.isReady()) {
    const msg = "Encrypted DataChannel is not open.";
    ErrorLogger.capture("FILE", msg, `dc=${localDc?.readyState}, crypto=${CryptoLayer.isReady()}`);
    ui.actionsEl.innerHTML = "";
    ui.statusEl.textContent = "Transfer failed: " + msg;
    return;
  }

  // Dynamically respect negotiated SCTP maxMessageSize (leave 512B margin for header + AES-GCM tag/IV)
  const negotiatedMax = localPc?.sctp?.maxMessageSize || 65536;
  const chunkSize = Math.min(FILE_CHUNK_SIZE, Math.max(1024, Math.floor(negotiatedMax - 512)));

  ui.track.classList.remove("hidden");
  ui.statusEl.textContent = "Sending encrypted...";

  activeOutgoingSending = true;
  let sentBytes = 0;

  try {
    for (const [fileId, entry] of files.entries()) {
      if (batch.cancelled) break;
      const { file, name, sha256 } = entry;
      const totalChunks = file.size === 0 ? 0 : Math.ceil(file.size / chunkSize);

      for (let index = 0; index < totalChunks; index++) {
        if (batch.cancelled) break;
        if (dataChannel !== localDc || localDc.readyState !== "open" || !CryptoLayer.isReady()) {
          throw new Error(`Connection closed during transfer (sent ${sentBytes}/${totalSize} bytes, dc=${localDc.readyState}).`);
        }
        await waitForBufferDrain(localDc);
        const start = index * chunkSize;
        const end = Math.min(start + chunkSize, file.size);
        const chunkBytes = new Uint8Array(await file.slice(start, end).arrayBuffer());

        const headerBytes = encUtf8.encode(JSON.stringify({ kind: "file-chunk", batchId, fileId, index, total: totalChunks }));
        const plainEnv = new Uint8Array(4 + headerBytes.length + chunkBytes.length);
        new DataView(plainEnv.buffer).setUint32(0, headerBytes.length, false);
        plainEnv.set(headerBytes, 4);
        plainEnv.set(chunkBytes, 4 + headerBytes.length);

        const encryptedFrame = await CryptoLayer.encryptBytes(plainEnv, "SC-FILE-CHUNK-V1");
        if (dataChannel !== localDc || localDc.readyState !== "open") {
          throw new Error("DataChannel closed before encrypted chunk could be sent.");
        }
        // Send an exact standalone ArrayBuffer slice to avoid any TypedArray view-offset issues
        const exactBuf = encryptedFrame.buffer.slice(
          encryptedFrame.byteOffset,
          encryptedFrame.byteOffset + encryptedFrame.byteLength
        );
        localDc.send(exactBuf);
        lastPeerActivityTs = Date.now();

        sentBytes += chunkBytes.length;
        const pct = totalSize > 0 ? Math.min(100, Math.round((sentBytes / totalSize) * 100)) : 100;
        ui.fill.style.width = `${pct}%`;
        ui.statusEl.textContent = `Sending encrypted: ${name} (${pct}%)`;
      }

      if (!batch.cancelled) {
        await sendEncryptedControl({
          kind: "file-complete",
          batchId,
          fileId,
          sha256,
          expectedChunks: totalChunks,
          totalBytes: file.size
        });
      }
    }

    if (!batch.cancelled) {
      ui.fill.style.width = "100%";
      ui.actionsEl.innerHTML = "";
      ui.statusEl.textContent = "Sent (waiting for save confirmation...)";
      recordTranscriptFile({
        direction: "sent",
        summary: Array.from(files.values()).map(f => `${f.name} (${formatBytes(f.size)})`).join(", ")
      });
    }
  } catch (err) {
    ErrorLogger.capture("FILE", `Outgoing file transfer failed (${batchId})`, {
      error: err?.message || String(err),
      stack: err?.stack,
      sentBytes,
      totalSize,
      chunkSize,
      negotiatedMax,
      dcState: localDc?.readyState,
      pcState: localPc?.connectionState
    });
    ui.actionsEl.innerHTML = "";
    ui.statusEl.textContent = "Transfer failed: " + err.message;
  } finally {
    activeOutgoingSending = false;
  }
}

function invokeChromeDownloadsOpen(downloadId, fileName) {
  if (!chrome.downloads || typeof chrome.downloads.open !== "function") {
    ErrorLogger.warn("FILE", "chrome.downloads.open unavailable — extension reload or downloads.open permission needed.");
    showToast("Reload Secure Comm on chrome://extensions to enable opening files.");
    return;
  }
  try {
    // Must be called synchronously inside the user gesture (dblclick / click)
    chrome.downloads.open(downloadId);
    // Check immediately for synchronous runtime errors (e.g. missing permission)
    if (chrome.runtime.lastError) {
      const msg = chrome.runtime.lastError.message || "Could not open file.";
      ErrorLogger.warn("FILE", `chrome.downloads.open failed for ${fileName}: ${msg}`);
      showToast(`Could not open ${fileName}: ${msg}`);
      return;
    }
    // Async verification in case the file was moved/deleted since saving
    if (typeof chrome.downloads.search === "function") {
      chrome.downloads.search({ id: downloadId }, (items) => {
        if (chrome.runtime.lastError) return;
        const item = Array.isArray(items) ? items[0] : null;
        if (!item) {
          showToast(`"${fileName}" is no longer in Chrome's Downloads history.`);
        } else if (item.exists === false) {
          showToast(`"${fileName}" was moved or deleted from its saved location.`);
        } else if (item.state !== "complete") {
          showToast(`"${fileName}" has not finished saving yet (${item.state}).`);
        }
      });
    }
  } catch (err) {
    ErrorLogger.capture("FILE", `Failed to open saved file ${fileName}`, err);
    showToast(`Could not open ${fileName}: ${err?.message || "Permission error"}`);
  }
}

function openSavedFileWithSystemApp(downloadId, fileName) {
  if (RISKY_OPEN_EXTENSIONS.test(fileName)) {
    pendingOpenConfirm = { downloadId, fileName };
    $("openFileConfirmText").textContent =
      `"${fileName}" is a script or executable file type that can run code on your computer. Only open it if you trust the sender and expected this file.`;
    $("openFileConfirmModal").classList.remove("hidden");
    return;
  }
  invokeChromeDownloadsOpen(downloadId, fileName);
}

function markFileRowOpenable(batch, st, downloadId) {
  const rowInfo = batch.ui.rowEls?.get(st.fileId);
  if (!rowInfo) return;
  const { row, nameEl, metaEl } = rowInfo;
  const displayName = st.saveName || st.name;

  row.classList.remove("saved-fs");
  row.classList.add("saved-openable");
  row.title = `Saved — double-click to open "${displayName}" with your default system app`;

  if (!metaEl.querySelector(".file-open-hint")) {
    const hint = document.createElement("span");
    hint.className = "file-open-hint";
    hint.textContent = "Open";
    hint.title = "Double-click row to open with default system app";
    metaEl.appendChild(hint);
  }

  if (!metaEl.querySelector(".file-folder-btn") && chrome.downloads && typeof chrome.downloads.show === "function") {
    const folderBtn = document.createElement("button");
    folderBtn.className = "file-folder-btn";
    folderBtn.innerHTML = "&#128193;";
    folderBtn.title = "Show in folder";
    folderBtn.onclick = (e) => {
      e.stopPropagation();
      chrome.downloads.show(downloadId);
    };
    folderBtn.ondblclick = (e) => e.stopPropagation();
    metaEl.appendChild(folderBtn);
  }

  nameEl.title = `Double-click to open "${displayName}"`;
  row.ondblclick = (e) => {
    e.preventDefault();
    openSavedFileWithSystemApp(downloadId, displayName);
  };
}

function markFileRowSavedFs(batch, st) {
  const rowInfo = batch.ui.rowEls?.get(st.fileId);
  if (!rowInfo) return;
  const { row, metaEl } = rowInfo;
  const displayName = st.saveName || st.name;

  row.classList.add("saved-fs");
  row.title = `Saved to chosen folder — open "${displayName}" from Finder / File Explorer (large files streamed directly to disk cannot be launched by Chrome extensions).`;
  if (!metaEl.querySelector(".file-open-hint")) {
    const badge = document.createElement("span");
    badge.className = "file-open-hint";
    badge.textContent = "Saved";
    metaEl.appendChild(badge);
  }
  row.ondblclick = () => {
    showToast(`"${displayName}" was streamed directly to disk (>250 MB). Open it from the folder you chose.`, 4200);
  };
}

function saveBlobWithChromeDownloads(blob, filename) {
  return new Promise((resolve, reject) => {
    const url = URL.createObjectURL(blob);
    let settled = false;
    let dlId = null;
    let timeoutId = null;

    const cleanup = () => {
      if (timeoutId) clearTimeout(timeoutId);
      if (chrome.downloads?.onChanged) {
        chrome.downloads.onChanged.removeListener(onChanged);
      }
      // Small grace period before revoking URL after completion/interruption
      setTimeout(() => URL.revokeObjectURL(url), 3000);
    };

    const finishOk = (id) => {
      if (settled) return;
      settled = true;
      cleanup();
      resolve(id);
    };

    const finishErr = (msg) => {
      if (settled) return;
      settled = true;
      cleanup();
      reject(new Error(msg));
    };

    const onChanged = (delta) => {
      if (dlId === null || delta.id !== dlId) return;
      if (delta.state?.current === "complete") {
        finishOk(dlId);
      } else if (delta.state?.current === "interrupted") {
        const reason = delta.error?.current || "Save cancelled or interrupted";
        finishErr(reason === "USER_CANCELED" ? "Save cancelled." : reason);
      }
    };

    if (chrome.downloads?.onChanged) {
      chrome.downloads.onChanged.addListener(onChanged);
    }

    timeoutId = setTimeout(() => {
      finishErr("Save dialog timed out.");
    }, DOWNLOAD_COMPLETE_TIMEOUT_MS);

    try {
      chrome.downloads.download({ url, filename, saveAs: true }, (id) => {
        if (chrome.runtime.lastError || typeof id !== "number") {
          finishErr(chrome.runtime.lastError?.message || "Save cancelled.");
          return;
        }
        dlId = id;
        // Handle ultra-fast saves that finished before callback returned
        if (typeof chrome.downloads.search === "function") {
          chrome.downloads.search({ id }, (items) => {
            const item = Array.isArray(items) ? items[0] : null;
            if (!item) return;
            if (item.state === "complete") finishOk(id);
            else if (item.state === "interrupted") finishErr(item.error || "Save cancelled.");
          });
        }
      });
    } catch (err) {
      finishErr(err?.message || "Failed to start Save-As dialog.");
    }
  });
}

function updateIncomingBatchCompletionUI(batchId, batch) {
  const states = Array.from(batch.files.values());
  const pending = states.some(f => !f.saved && !f.saveFailed);
  if (pending) return;

  const savedCount = states.filter(f => f.saved).length;
  const failedCount = states.filter(f => f.saveFailed).length;
  const anyOpenable = states.some(f => f.saved && typeof f.downloadId === "number");

  batch.ui.fill.style.width = "100%";
  if (failedCount === 0) {
    batch.ui.statusEl.textContent = anyOpenable
      ? `Saved securely — double-click ${savedCount === 1 ? "file" : "a file"} to open ✓`
      : `Saved securely (${savedCount} file${savedCount === 1 ? "" : "s"}) ✓`;
    recordTranscriptFile({
      direction: "received",
      summary: states.map(f => `${f.name} (${formatBytes(f.size)})`).join(", ")
    });
    showToast(anyOpenable ? "Saved! Double-click the file to open it." : "Encrypted file(s) saved!");
  } else {
    batch.ui.statusEl.textContent = `Completed: ${savedCount} saved, ${failedCount} failed/cancelled`;
  }
  incomingBatches.delete(batchId);
}

async function handleIncomingFileOffer(msg) {
  const { batchId, sender, files, totalSize } = msg;
  if (!batchId || !Array.isArray(files) || files.length === 0) return;

  const safeFiles = files.map(f => ({
    fileId: f.fileId,
    name: sanitizeFileName(f.name),
    size: Number(f.size) || 0,
    type: f.type || "application/octet-stream",
    sha256: f.sha256 || null
  }));

  const ui = createFileCard({ batchId, sender, files: safeFiles, isMe: false, totalSize: Number(totalSize) || 0 });
  const fileStates = new Map();
  safeFiles.forEach(f => {
    fileStates.set(f.fileId, {
      ...f,
      receivedBytes: 0,
      expectedIndex: 0,
      writable: null,
      chunks: [],
      mode: "pending",
      saved: false,
      saveFailed: false,
      handedToSave: false,
      downloadId: null,
      failedError: null
    });
  });

  const acceptBtn = document.createElement("button");
  acceptBtn.className = "success icon-btn";
  acceptBtn.textContent = "Accept & Save";

  const declineBtn = document.createElement("button");
  declineBtn.className = "danger icon-btn";
  declineBtn.textContent = "Decline";

  acceptBtn.onclick = async () => {
    acceptBtn.disabled = true;
    const hasDownloadsApi = Boolean(chrome.downloads && typeof chrome.downloads.download === "function");
    const needsDiskStream = safeFiles.some(f => f.size > DOWNLOAD_OPEN_MAX_BYTES) || !hasDownloadsApi;

    if (!needsDiskStream) {
      // Save via chrome.downloads Save-As prompt so EVERY saved file gets a downloadId
      // and can be double-clicked right from chat to open in the default system program.
      for (const f of safeFiles) {
        fileStates.get(f.fileId).mode = "download";
      }
    } else {
      try {
        if (safeFiles.length === 1 && typeof window.showSaveFilePicker === "function") {
          const f = safeFiles[0];
          const handle = await window.showSaveFilePicker({ suggestedName: f.name });
          const writable = await handle.createWritable();
          const st = fileStates.get(f.fileId);
          st.writable = writable;
          st.mode = "fs";
        } else if (safeFiles.length > 1 && typeof window.showDirectoryPicker === "function") {
          const dirHandle = await window.showDirectoryPicker({ mode: "readwrite" });
          const usedNames = new Set();
          for (const f of safeFiles) {
            let targetName = f.name;
            if (usedNames.has(targetName.toLowerCase())) {
              const dot = targetName.lastIndexOf(".");
              const stem = dot > 0 ? targetName.slice(0, dot) : targetName;
              const ext = dot > 0 ? targetName.slice(dot) : "";
              let n = 1;
              while (usedNames.has(`${stem} (${n})${ext}`.toLowerCase())) n++;
              targetName = `${stem} (${n})${ext}`;
            }
            usedNames.add(targetName.toLowerCase());
            const fh = await dirHandle.getFileHandle(targetName, { create: true });
            const st = fileStates.get(f.fileId);
            st.saveName = targetName;
            st.writable = await fh.createWritable();
            st.mode = "fs";
          }
        } else {
          for (const f of safeFiles) {
            fileStates.get(f.fileId).mode = "download";
          }
        }
      } catch (err) {
        acceptBtn.disabled = false;
        if (err && err.name === "AbortError") {
          showToast("Save dialog cancelled — file transfer not accepted.");
          return;
        }
        ErrorLogger.warn("FILE", `File System picker failed (${err?.name}): falling back to Save-As download`, err);
        showToast("Using browser Save-As prompt for received file(s).");
        for (const f of safeFiles) {
          const st = fileStates.get(f.fileId);
          if (st.writable) {
            try { await st.writable.abort(); } catch {}
            st.writable = null;
          }
          st.mode = "download";
        }
      }
    }

    ui.actionsEl.innerHTML = "";
    ui.track.classList.remove("hidden");
    ui.statusEl.textContent = "Accepted — waiting for encrypted chunks...";
    try {
      await sendEncryptedControl({
        kind: "file-accept",
        batchId,
        acceptedFileIds: safeFiles.map(f => f.fileId)
      });
    } catch (err) {
      ErrorLogger.capture("FILE", "Failed to send file-accept control message", err);
      ui.statusEl.textContent = "Accept failed: " + err.message;
    }
  };

  declineBtn.onclick = async () => {
    ui.actionsEl.innerHTML = "";
    ui.statusEl.textContent = "Declined";
    incomingBatches.delete(batchId);
    try { await sendEncryptedControl({ kind: "file-decline", batchId }); } catch {}
    recordTranscriptFile({
      direction: "declined",
      summary: safeFiles.map(f => f.name).join(", ")
    });
  };

  ui.actionsEl.append(declineBtn, acceptBtn);
  incomingBatches.set(batchId, {
    sender,
    files: fileStates,
    totalSize: Number(totalSize) || 0,
    totalReceived: 0,
    ui
  });
  showToast(`${getDisplayName(sender)} wants to send ${safeFiles.length} encrypted file(s).`, 4000);
}

async function handleIncomingBinaryFrame(arrayBuffer) {
  let plainEnv;
  try {
    plainEnv = await CryptoLayer.decryptBytes(arrayBuffer, "SC-FILE-CHUNK-V1");
  } catch (err) {
    ErrorLogger.capture("CRYPTO", "Failed to decrypt incoming file chunk", {
      error: err?.message || String(err),
      byteLength: arrayBuffer?.byteLength
    });
    return;
  }
  if (plainEnv.length < 4) {
    ErrorLogger.warn("FILE", `Malformed decrypted file frame (len=${plainEnv.length})`);
    return;
  }
  lastPeerActivityTs = Date.now();

  const headerLen = new DataView(plainEnv.buffer, plainEnv.byteOffset, 4).getUint32(0, false);
  if (plainEnv.length < 4 + headerLen) {
    ErrorLogger.warn("FILE", `Truncated file chunk header (headerLen=${headerLen}, envLen=${plainEnv.length})`);
    return;
  }
  let header;
  try {
    header = JSON.parse(decUtf8.decode(plainEnv.slice(4, 4 + headerLen)));
  } catch (err) {
    ErrorLogger.capture("FILE", "Invalid JSON in file chunk header", err);
    return;
  }
  if (header.kind !== "file-chunk") return;

  const batch = incomingBatches.get(header.batchId);
  if (!batch) {
    ErrorLogger.warn("FILE", `Received chunk for unknown/closed batch ${header.batchId}`);
    return;
  }
  const st = batch.files.get(header.fileId);
  if (!st || st.mode === "pending") {
    ErrorLogger.warn("FILE", `Received chunk for unaccepted file ${header.fileId} (mode=${st?.mode})`);
    return;
  }
  if (st.failedError) return;

  if (typeof header.index === "number" && header.index !== st.expectedIndex) {
    st.failedError = `Out-of-order chunk (expected #${st.expectedIndex}, got #${header.index})`;
    ErrorLogger.capture("FILE", st.failedError, { file: st.name, batchId: header.batchId });
    return;
  }
  st.expectedIndex++;

  const chunkBytes = plainEnv.slice(4 + headerLen);
  if (st.mode === "fs" && st.writable) {
    try {
      await st.writable.write(chunkBytes);
    } catch (err) {
      ErrorLogger.warn("FILE", `Direct disk write failed on ${st.name} (chunk #${header.index}); ${st.receivedBytes === 0 ? "switching to Save-As download fallback" : "aborting"}`, err);
      try { await st.writable.abort(); } catch {}
      st.writable = null;
      if (st.receivedBytes === 0) {
        st.mode = "download";
        st.chunks.push(chunkBytes);
      } else {
        st.failedError = `Disk write failed: ${err?.message || String(err)}`;
        return;
      }
    }
  } else {
    st.chunks.push(chunkBytes);
  }
  st.receivedBytes += chunkBytes.length;
  batch.totalReceived += chunkBytes.length;

  const pct = batch.totalSize > 0 ? Math.min(100, Math.round((batch.totalReceived / batch.totalSize) * 100)) : 100;
  batch.ui.fill.style.width = `${pct}%`;
  batch.ui.statusEl.textContent = `Receiving encrypted: ${st.name} (${pct}%)`;
}

async function handleIncomingFileComplete(msg) {
  const { batchId, fileId, sha256, expectedChunks } = msg;
  const batch = incomingBatches.get(batchId);
  if (!batch) return;
  const st = batch.files.get(fileId);
  if (!st) return;

  try {
    if (st.failedError) {
      throw new Error(st.failedError);
    }
    if (st.receivedBytes !== st.size) {
      throw new Error(
        `Incomplete transfer (${st.receivedBytes} of ${st.size} bytes, ${st.expectedIndex}/${expectedChunks ?? "?"} chunks received).`
      );
    }

    if (st.mode === "fs" && st.writable) {
      await st.writable.close();
      st.writable = null;
      st.saved = true;
      markFileRowSavedFs(batch, st);
      await sendEncryptedControl({ kind: "file-saved", batchId, fileId, ok: true }).catch(() => {});
      updateIncomingBatchCompletionUI(batchId, batch);
      return;
    }

    // Buffer into Blob, verify SHA-256 BEFORE presenting OS Save-As dialog
    const blob = new Blob(st.chunks, { type: st.type || "application/octet-stream" });
    st.chunks = [];
    if (sha256 && blob.size <= FILE_HASH_MAX_BYTES) {
      const actualHash = await computeSha256Hex(await blob.arrayBuffer());
      if (actualHash !== sha256) {
        throw new Error("SHA-256 integrity mismatch — file rejected.");
      }
    }

    st.handedToSave = true;
    const saveName = st.saveName || st.name;
    batch.ui.statusEl.textContent = `Choose where to save ${saveName}...`;

    // Queue OS Save-As dialogs separately from dcMessageQueue so P2P heartbeats & chat keep flowing!
    saveDialogQueue = saveDialogQueue
      .then(async () => {
        try {
          if (chrome.downloads && typeof chrome.downloads.download === "function") {
            const dlId = await saveBlobWithChromeDownloads(blob, saveName);
            st.downloadId = dlId;
            st.saved = true;
            markFileRowOpenable(batch, st, dlId);
            await sendEncryptedControl({ kind: "file-saved", batchId, fileId, ok: true }).catch(() => {});
          } else {
            const url = URL.createObjectURL(blob);
            const a = document.createElement("a");
            a.href = url;
            a.download = saveName;
            a.click();
            setTimeout(() => URL.revokeObjectURL(url), 15000);
            st.saved = true;
            await sendEncryptedControl({ kind: "file-saved", batchId, fileId, ok: true }).catch(() => {});
          }
        } catch (saveErr) {
          st.saveFailed = true;
          ErrorLogger.capture("FILE", `Receiver save failed for ${saveName}: ${saveErr.message}`, {
            batchId,
            fileId,
            receivedBytes: st.receivedBytes,
            expectedSize: st.size,
            mode: st.mode
          });
          batch.ui.statusEl.textContent = `Error saving ${saveName}: ${saveErr.message}`;
          await sendEncryptedControl({ kind: "file-saved", batchId, fileId, ok: false, error: saveErr.message }).catch(() => {});
        } finally {
          updateIncomingBatchCompletionUI(batchId, batch);
        }
      })
      .catch(() => {});
  } catch (err) {
    st.saveFailed = true;
    ErrorLogger.capture("FILE", `Receiver verification failed for ${st.name}: ${err.message}`, {
      batchId,
      fileId,
      receivedBytes: st.receivedBytes,
      expectedSize: st.size,
      receivedChunks: st.expectedIndex,
      expectedChunks,
      mode: st.mode,
      stack: err?.stack
    });
    if (st.writable) {
      try { await st.writable.abort(); } catch {}
      st.writable = null;
    }
    st.chunks = [];
    batch.ui.statusEl.textContent = `Error saving ${st.name}: ${err.message}`;
    await sendEncryptedControl({ kind: "file-saved", batchId, fileId, ok: false, error: err.message }).catch(() => {});
    updateIncomingBatchCompletionUI(batchId, batch);
  }
}

function clearPendingTransfers() {
  for (const [, batch] of outgoingBatches.entries()) {
    batch.cancelled = true;
  }
  outgoingBatches.clear();
  for (const [batchId, batch] of incomingBatches.entries()) {
    let anyHandedToSave = false;
    for (const [, st] of batch.files.entries()) {
      if (st.handedToSave) {
        anyHandedToSave = true;
        continue;
      }
      if (st.writable) {
        st.writable.abort().catch(() => {});
        st.writable = null;
      }
      st.chunks = [];
    }
    if (!anyHandedToSave) {
      incomingBatches.delete(batchId);
    }
  }
  activeOutgoingSending = false;
}

// Attach button & file input listeners
$("attachFileBtn").addEventListener("click", () => {
  if (!isPeerConnected(activePeerEmail)) {
    return showToast("Connect to a peer first to send encrypted files.");
  }
  $("fileInput").value = "";
  $("fileInput").click();
});

$("fileInput").addEventListener("change", (e) => {
  handleSelectedFilesToSend(e.target.files);
});

// Drag & drop files directly onto #chatLog
const chatLogEl = $("chatLog");
chatLogEl.addEventListener("dragover", (e) => {
  e.preventDefault();
  if (isPeerConnected(activePeerEmail)) chatLogEl.classList.add("drag-over");
});
chatLogEl.addEventListener("dragleave", () => chatLogEl.classList.remove("drag-over"));
chatLogEl.addEventListener("drop", (e) => {
  e.preventDefault();
  chatLogEl.classList.remove("drag-over");
  if (e.dataTransfer?.files?.length) {
    handleSelectedFilesToSend(e.dataTransfer.files);
  }
});

// --- Mic/Cam Permission Modal (Hardware-Aware) ---
function refreshPermModalUI() {
  if (!hardwareState.hasMic) {
    $("micPermState").textContent = "Not detected on this device";
    $("toggleMicPermBtn").classList.add("hidden");
  } else {
    $("toggleMicPermBtn").classList.remove("hidden");
    $("micPermState").textContent = permState.micAllowed ? "Allowed" : "Denied / Off";
    $("toggleMicPermBtn").textContent = permState.micAllowed ? "Turn Off" : "Allow";
    $("toggleMicPermBtn").className = permState.micAllowed ? "danger icon-btn" : "success icon-btn";
  }

  if (!hardwareState.hasCam) {
    $("camPermState").textContent = "Not detected on this device";
    $("toggleCamPermBtn").classList.add("hidden");
  } else {
    $("toggleCamPermBtn").classList.remove("hidden");
    $("camPermState").textContent = permState.camAllowed ? "Allowed" : "Denied / Off";
    $("toggleCamPermBtn").textContent = permState.camAllowed ? "Turn Off" : "Allow";
    $("toggleCamPermBtn").className = permState.camAllowed ? "danger icon-btn" : "success icon-btn";
  }
}

$("permBtn").addEventListener("click", async () => {
  await detectHardware();
  $("permModal").classList.remove("hidden");
});
$("closePermModalBtn").addEventListener("click", () => $("permModal").classList.add("hidden"));

$("toggleMicPermBtn").addEventListener("click", async () => {
  if (!hardwareState.hasMic) return;
  if (!permState.micAllowed) {
    try {
      const s = await navigator.mediaDevices.getUserMedia({ audio: true });
      s.getTracks().forEach(t => t.stop());
      permState.micAllowed = true;
    } catch {
      chrome.tabs.create({ url: chrome.runtime.getURL("permissions.html") });
      return;
    }
  } else {
    permState.micAllowed = false;
    if (localStream) localStream.getAudioTracks().forEach(t => { t.stop(); localStream.removeTrack(t); });
  }
  await Vault.setLocal("permState", permState);
  refreshPermModalUI();
});

$("toggleCamPermBtn").addEventListener("click", async () => {
  if (!hardwareState.hasCam) return;
  if (!permState.camAllowed) {
    try {
      const s = await navigator.mediaDevices.getUserMedia({ video: true });
      s.getTracks().forEach(t => t.stop());
      permState.camAllowed = true;
    } catch {
      chrome.tabs.create({ url: chrome.runtime.getURL("permissions.html") });
      return;
    }
  } else {
    permState.camAllowed = false;
    if (localStream) localStream.getVideoTracks().forEach(t => { t.stop(); localStream.removeTrack(t); });
    $("localVideo").classList.add("hidden");
  }
  await Vault.setLocal("permState", permState);
  refreshPermModalUI();
});

// --- P2P Encrypted Heartbeat & Liveness Watchdog ---
function stopP2pWatchdog() {
  if (p2pHeartbeatTimer) {
    clearInterval(p2pHeartbeatTimer);
    p2pHeartbeatTimer = null;
  }
  if (p2pDisconnectTimer) {
    clearTimeout(p2pDisconnectTimer);
    p2pDisconnectTimer = null;
  }
  lastPeerActivityTs = 0;
}

function detachAndCloseDataChannel(targetDc) {
  if (!targetDc) return;
  try {
    targetDc.onopen = null;
    targetDc.onclose = null;
    targetDc.onerror = null;
    targetDc.onmessage = null;
    if (targetDc.readyState !== "closed") {
      targetDc.close();
    }
  } catch {}
}

function startP2pWatchdog() {
  stopP2pWatchdog();
  const watchPc = pc;
  const watchDc = dataChannel;
  lastPeerActivityTs = Date.now();
  p2pHeartbeatTimer = setInterval(async () => {
    if (pc !== watchPc || dataChannel !== watchDc) {
      stopP2pWatchdog();
      return;
    }
    const dcOpen = watchDc && watchDc.readyState === "open";
    const pcBroken = !watchPc || watchPc.connectionState === "failed" || watchPc.connectionState === "closed";
    if (!dcOpen || !CryptoLayer.isReady() || pcBroken) {
      stopP2pWatchdog();
      ErrorLogger.warn("WEBRTC", `Watchdog teardown (dc=${watchDc?.readyState}, pc=${watchPc?.connectionState}, crypto=${CryptoLayer.isReady()})`);
      await terminateAllConnections(false);
      addSystemMessage("Secure connection lost. Torn down.");
      return;
    }

    // Do not falsely time out while saturating a slow uplink during active encrypted file transfer
    const sendingLargeFile = activeOutgoingSending && watchDc.bufferedAmount > 0 && watchPc.iceConnectionState === "connected";
    if (!sendingLargeFile && Date.now() - lastPeerActivityTs > P2P_TIMEOUT_MS) {
      stopP2pWatchdog();
      ErrorLogger.warn("WEBRTC", `Peer heartbeat timeout after ${Date.now() - lastPeerActivityTs}ms`);
      await terminateAllConnections(false);
      addSystemMessage("Peer unresponsive (heartbeat timeout). Connection torn down.");
      showToast("Peer disconnected — secure session ended.");
      return;
    }

    try {
      const pingPayload = JSON.stringify({ kind: "ping", ts: Date.now() });
      const encrypted = await CryptoLayer.encryptText(pingPayload);
      if (pc !== watchPc || dataChannel !== watchDc || watchDc.readyState !== "open") return;
      watchDc.send(encrypted);
    } catch (err) {
      if (pc !== watchPc || dataChannel !== watchDc) return;
      stopP2pWatchdog();
      ErrorLogger.capture("WEBRTC", "Heartbeat send failed on DataChannel", err);
      await terminateAllConnections(false);
      addSystemMessage("Secure channel send failed. Connection torn down.");
    }
  }, P2P_PING_INTERVAL_MS);
}

// --- Terminate All Open Connections ---
async function terminateAllConnections(notifyPeer = true) {
  stopP2pWatchdog();
  clearPendingTransfers();
  if (notifyPeer && activePeerEmail) {
    sendSignal({ type: "hangup", to: activePeerEmail, from: currentUser?.email });
  }
  if (localStream) {
    localStream.getTracks().forEach(t => t.stop());
    localStream = null;
  }
  detachAndCloseDataChannel(dataChannel);
  dataChannel = null;
  dcEpoch++;
  dcMessageQueue = Promise.resolve();
  detachAndClosePc(pc);
  pc = null;
  pcEpoch++;
  $("localVideo").srcObject = null;
  $("remoteVideo").srcObject = null;
  $("videoStage").classList.add("hidden");
  $("consentBanner").classList.add("hidden");
  pendingConsent = null;
  isMuted = false;
  videoEnabled = false;
  $("muteBtn").textContent = "Mute";
  $("camBtn").textContent = "Request Video";
  pendingIceCandidates = [];
  activePeerEmail = null;
  await closeAllOpenSessions();
  CryptoLayer.reset();
  updatePqcIndicator(false);
}

async function forceReloadExtension() {
  await terminateAllConnections(true);
  handleLockVault(true);
  if (ws) {
    try { ws.close(); } catch {}
    ws = null;
  }
  chrome.runtime.sendMessage({ type: "FORCE_RELOAD" });
  setTimeout(() => chrome.runtime.reload(), 150);
}

$("reloadExtBtn").addEventListener("click", forceReloadExtension);

// --- Auth ---
$("googleLoginBtn").addEventListener("click", () => {
  $("authStatus").textContent = "Signing in with Google...";
  chrome.runtime.sendMessage({ type: "GOOGLE_LOGIN" }, async (res) => {
    if (!res?.ok) {
      $("authStatus").textContent = "Login failed: " + (res?.error || "Unknown");
      return;
    }
    await storageReadyPromise;
    currentUser = res.profile;
    await Vault.setLocal("savedUser", currentUser);
    await Vault.setLocal("savedServerUrl", $("serverUrl").value.trim());
    enterApp();
  });
});

$("bioUnlockBtn").addEventListener("click", async () => {
  await storageReadyPromise;
  const savedUser = await Vault.getLocal("savedUser", null);
  const { bioCredId } = await chrome.storage.local.get(["bioCredId"]);
  if (!savedUser) {
    $("authStatus").textContent = "Sign in with Google once first to bind biometrics.";
    return;
  }
  try {
    if (!bioCredId) {
      const cred = await navigator.credentials.create({
        publicKey: {
          challenge: crypto.getRandomValues(new Uint8Array(32)),
          rp: { name: "Secure Comm Extension" },
          user: { id: encUtf8.encode(savedUser.email), name: savedUser.email, displayName: savedUser.name || savedUser.email },
          pubKeyCredParams: [
            { type: "public-key", alg: -7 },
            { type: "public-key", alg: -257 }
          ],
          authenticatorSelection: { authenticatorAttachment: "platform", userVerification: "required" }
        }
      });
      await chrome.storage.local.set({ bioCredId: Array.from(new Uint8Array(cred.rawId)) });
    } else {
      await Vault.verifyBiometric(null);
    }
    currentUser = savedUser;
    await Vault.setLocal("savedServerUrl", $("serverUrl").value.trim());
    enterApp();
  } catch (err) {
    $("authStatus").textContent = "Biometric failed: " + err.message;
  }
});

$("logoutBtn").addEventListener("click", async () => {
  await terminateAllConnections(true);
  handleLockVault(true);
  closeSignalingSocket();
  activePeerEmail = null;
  selectedContactChipEmail = null;
  $("appSection").classList.add("hidden");
  $("authSection").classList.remove("hidden");
  $("chatLog").innerHTML = "";
  $("signalLog").innerHTML = "";
});

window.addEventListener("beforeunload", () => {
  if (activePeerEmail) {
    sendSignal({ type: "hangup", to: activePeerEmail, from: currentUser?.email });
  }
  handleLockVault(true);
  closeAllOpenSessions();
});

// --- Signaling ---
async function enterApp() {
  $("authSection").classList.add("hidden");
  $("appSection").classList.remove("hidden");
  $("userEmail").textContent = currentUser.email;
  updatePqcIndicator(false);

  await detectHardware();

  nicknames = (await Vault.getLocal("nicknames", {})) || {};
  callHistory = (await Vault.getLocal("callHistory", [])) || [];
  importedContacts = (await Vault.getLocal("importedContacts", [])) || [];
  renderHistoryChips();

  connectSignaling();
  // Silently flush any locally queued encrypted sessions to Google Drive if authorized
  Vault.syncPendingToDrive(currentUser.email, false).catch(() => {});

  setTimeout(() => {
    const input = $("msgInput");
    if (input) input.focus();
  }, 50);
}

function closeSignalingSocket() {
  intentionalWsClose = true;
  if (wsReconnectTimer) {
    clearTimeout(wsReconnectTimer);
    wsReconnectTimer = null;
  }
  if (ws) {
    const oldWs = ws;
    ws = null;
    try {
      oldWs.onopen = null;
      oldWs.onmessage = null;
      oldWs.onclose = null;
      oldWs.onerror = null;
      oldWs.close();
    } catch {}
  }
}

function connectSignaling() {
  if (!currentUser) return;
  if (ws && (ws.readyState === WebSocket.OPEN || ws.readyState === WebSocket.CONNECTING)) {
    return;
  }
  if (wsReconnectTimer) {
    clearTimeout(wsReconnectTimer);
    wsReconnectTimer = null;
  }
  intentionalWsClose = false;
  const url = $("serverUrl").value.trim() || DEFAULT_SIGNALING_URL;
  let currentWs;
  try {
    currentWs = new WebSocket(url);
  } catch (err) {
    ErrorLogger.capture("SIGNAL", `Failed to open WebSocket: ${url}`, err);
    addSystemMessage(`Signaling error: ${err?.message || "Invalid URL"}`);
    return;
  }
  ws = currentWs;

  currentWs.onopen = () => {
    if (ws !== currentWs) return;
    wsReconnectDelay = 1500;
    $("connDot").classList.add("online");
    sendSignal({ type: "register", email: currentUser.email });
    addSystemMessage(`Connected to signaling server (v${EXTENSION_VERSION}).`);
  };

  currentWs.onmessage = (event) => {
    if (ws !== currentWs) return;
    let msg;
    try {
      msg = JSON.parse(event.data);
    } catch (err) {
      ErrorLogger.warn("SIGNAL", "Invalid JSON signaling message", err);
      return;
    }
    signalQueue = signalQueue
      .then(() => {
        if (ws !== currentWs) return;
        return handleSignal(msg);
      })
      .catch((err) => {
        ErrorLogger.capture("SIGNAL", `Signal handler failed (${msg?.type || "unknown"})`, err);
        addSystemMessage(`Signal error (${msg?.type || "unknown"}): ${err?.name || "Error"}`);
      });
  };

  currentWs.onclose = (event) => {
    if (ws !== currentWs) return;
    $("connDot").classList.remove("online");
    ws = null;
    if (intentionalWsClose || !currentUser) return;
    if (event && event.code && event.code !== 1000 && event.code !== 1001) {
      ErrorLogger.warn("SIGNAL", `WebSocket closed unexpectedly (code=${event.code}, reason=${event.reason || "none"})`);
    }
    addSystemMessage(`Signaling disconnected. Reconnecting in ${Math.round(wsReconnectDelay / 1000)}s...`);
    wsReconnectTimer = setTimeout(() => {
      wsReconnectDelay = Math.min(wsReconnectDelay * 2, 15000);
      connectSignaling();
    }, wsReconnectDelay);
  };

  currentWs.onerror = () => {
    if (ws !== currentWs) return;
    ErrorLogger.capture("SIGNAL", `WebSocket error on ${url}`, `readyState=${currentWs.readyState}`);
  };
}

// --- WebRTC with Insertable Streams & Binary Encrypted File Channel ---
function detachAndClosePc(targetPc) {
  if (!targetPc) return;
  try {
    targetPc.onicecandidate = null;
    targetPc.onconnectionstatechange = null;
    targetPc.oniceconnectionstatechange = null;
    targetPc.ontrack = null;
    targetPc.ondatachannel = null;
    targetPc.close();
  } catch {}
}

function hasRemoteDesc(targetPc) {
  return Boolean(
    targetPc &&
    targetPc.signalingState !== "closed" &&
    targetPc.remoteDescription &&
    targetPc.remoteDescription.type
  );
}

async function flushPendingIceCandidates(targetPc = pc) {
  if (!hasRemoteDesc(targetPc) || targetPc !== pc) return;
  const queued = pendingIceCandidates.splice(0, pendingIceCandidates.length);
  for (const cand of queued) {
    if (targetPc !== pc || !hasRemoteDesc(targetPc)) return;
    try {
      await targetPc.addIceCandidate(new RTCIceCandidate(cand));
    } catch (err) {
      console.warn("Secure Comm: skipped queued ICE candidate:", targetPc.signalingState, err?.name, err?.message);
    }
  }
}

function createPeerConnection(peerEmail) {
  if (pc) detachAndClosePc(pc);
  pcEpoch++;
  pendingIceCandidates = [];
  activePeerEmail = peerEmail;
  const localPc = new RTCPeerConnection({ ...STUN_CONFIG, encodedInsertableStreams: true });
  pc = localPc;

  localPc.onicecandidate = (e) => {
    if (pc !== localPc || !e.candidate) return;
    sendSignal({ type: "ice", to: peerEmail, from: currentUser.email, candidate: e.candidate });
  };
  const handlePeerDropState = async (state) => {
    if (pc !== localPc) return;
    if (state === "connected" || state === "completed") {
      if (p2pDisconnectTimer) {
        clearTimeout(p2pDisconnectTimer);
        p2pDisconnectTimer = null;
      }
      lastPeerActivityTs = Date.now();
      updateActiveConnectionBanner();
    } else if (state === "disconnected") {
      if (!p2pDisconnectTimer) {
        p2pDisconnectTimer = setTimeout(async () => {
          p2pDisconnectTimer = null;
          if (pc === localPc && (localPc.connectionState === "disconnected" || localPc.iceConnectionState === "disconnected")) {
            await terminateAllConnections(false);
            addSystemMessage("Peer disconnected. Secure connection torn down.");
            showToast("Peer disconnected — secure session ended.");
          }
        }, 3000);
      }
    } else if (state === "failed" || state === "closed") {
      await terminateAllConnections(false);
      addSystemMessage("Secure P2P connection closed.");
    }
  };

  localPc.onconnectionstatechange = () => {
    if (pc === localPc) handlePeerDropState(localPc.connectionState);
  };
  localPc.oniceconnectionstatechange = () => {
    if (pc === localPc) handlePeerDropState(localPc.iceConnectionState);
  };
  localPc.ontrack = (e) => {
    if (pc !== localPc) return;
    CryptoLayer.attachReceiverTransform(e.receiver);
    $("videoStage").classList.remove("hidden");
    $("remoteVideo").srcObject = e.streams[0];
    if (e.track.kind === "video") {
      $("audioOnlyPlaceholder").classList.add("hidden");
      $("remoteVideo").classList.remove("hidden");
      upgradeActiveSessionMode("Video Call");
    }
  };
  localPc.ondatachannel = (e) => {
    if (pc !== localPc) return;
    setupDataChannel(e.channel);
  };
  return localPc;
}

function setupDataChannel(dc, modeLabel = "Chat") {
  if (dataChannel && dataChannel !== dc) {
    detachAndCloseDataChannel(dataChannel);
  }
  dataChannel = dc;
  const localDc = dc;
  const myDcEpoch = ++dcEpoch;
  dcMessageQueue = Promise.resolve();

  localDc.binaryType = "arraybuffer";
  try {
    localDc.bufferedAmountLowThreshold = DC_LOW_WATER;
  } catch {}

  localDc.onopen = async () => {
    if (dataChannel !== localDc || dcEpoch !== myDcEpoch) return;
    addSystemMessage(`Secure PQC connection open with ${getDisplayName(activePeerEmail)}`);
    startP2pWatchdog();
    updateActiveConnectionBanner();
    if (!activeSessionId) {
      await startHistorySession(activePeerEmail, modeLabel);
    }
    const input = $("msgInput");
    if (input) input.focus();
  };

  localDc.onclose = async () => {
    if (dataChannel !== localDc || dcEpoch !== myDcEpoch) return;
    await terminateAllConnections(false);
    addSystemMessage("P2P connection closed.");
  };

  localDc.onerror = async (ev) => {
    if (dataChannel !== localDc || dcEpoch !== myDcEpoch) return;
    const errObj = ev?.error || null;
    ErrorLogger.capture("WEBRTC", `DataChannel error (state=${localDc.readyState})`, {
      name: errObj?.name,
      message: errObj?.message,
      errorDetail: errObj?.errorDetail,
      sctpCauseCode: errObj?.sctpCauseCode,
      bufferedAmount: localDc.bufferedAmount
    });
    if (localDc.readyState === "closed" || localDc.readyState === "closing") {
      await terminateAllConnections(false);
      addSystemMessage("P2P connection error. Torn down.");
    } else {
      addSystemMessage(`DataChannel warning: ${errObj?.message || "transfer error"}`);
    }
  };

  localDc.onmessage = (e) => {
    if (dataChannel !== localDc || dcEpoch !== myDcEpoch) return;
    const rawData = e.data;
    // Process all incoming control + binary frames strictly in arrival order so file-complete
    // NEVER overtakes in-flight disk writes for preceding binary chunks.
    dcMessageQueue = dcMessageQueue
      .then(async () => {
        if (dataChannel !== localDc || dcEpoch !== myDcEpoch) return;
        if (!CryptoLayer.isReady()) return;

        if (rawData instanceof ArrayBuffer) {
          await handleIncomingBinaryFrame(rawData);
          return;
        }
        if (ArrayBuffer.isView(rawData)) {
          const buf = rawData.buffer.slice(rawData.byteOffset, rawData.byteOffset + rawData.byteLength);
          await handleIncomingBinaryFrame(buf);
          return;
        }
        if (rawData instanceof Blob) {
          await handleIncomingBinaryFrame(await rawData.arrayBuffer());
          return;
        }

        let data;
        try {
          const raw = await CryptoLayer.decryptText(rawData);
          data = JSON.parse(raw);
        } catch (err) {
          ErrorLogger.capture("CRYPTO", "Failed to decrypt incoming DataChannel text message", err);
          return;
        }

        lastPeerActivityTs = Date.now();

        if (data.kind === "ping") {
          try {
            const pongPayload = JSON.stringify({ kind: "pong", ts: data.ts });
            if (dataChannel === localDc && localDc.readyState === "open") {
              localDc.send(await CryptoLayer.encryptText(pongPayload));
            }
          } catch {}
          return;
        }
        if (data.kind === "pong") return;

        if (data.kind === "chat") {
          $("typingIndicator").classList.add("hidden");
          addChatMessage({ id: data.id, sender: data.sender, text: data.text, isMe: false });
          recordTranscriptMessage({
            id: data.id,
            sender: getDisplayName(data.sender),
            isMe: false,
            text: data.text,
            ts: new Date().toLocaleTimeString([], { hour: "2-digit", minute: "2-digit" })
          });
        } else if (data.kind === "typing") {
          $("typingUser").textContent = `${getDisplayName(data.sender)} is typing`;
          $("typingIndicator").classList.remove("hidden");
          clearTimeout(remoteTypingTimer);
          remoteTypingTimer = setTimeout(() => $("typingIndicator").classList.add("hidden"), 2500);
        } else if (data.kind === "edit") {
          applyMessageEdit(data.id, data.text);
        } else if (data.kind === "recall") {
          applyMessageRecall(data.id);
        } else if (data.kind === "file-offer") {
          await handleIncomingFileOffer(data);
        } else if (data.kind === "file-accept") {
          // IMPORTANT: do NOT await outgoing transfer inside dcMessageQueue,
          // otherwise heartbeats, chat, and file-cancel would stall until transfer finishes!
          sendAcceptedOutgoingBatch(data.batchId).catch((err) => {
            ErrorLogger.capture("FILE", "Outgoing batch rejected", err);
          });
        } else if (data.kind === "file-decline") {
          const b = outgoingBatches.get(data.batchId);
          if (b) {
            b.ui.actionsEl.innerHTML = "";
            b.ui.statusEl.textContent = "Declined by peer";
            outgoingBatches.delete(data.batchId);
          }
        } else if (data.kind === "file-cancel") {
          const b = incomingBatches.get(data.batchId);
          if (b) {
            b.ui.actionsEl.innerHTML = "";
            b.ui.statusEl.textContent = "Cancelled by sender";
            for (const [, st] of b.files.entries()) {
              if (st.writable) { try { await st.writable.abort(); } catch {} }
              st.chunks = [];
            }
            incomingBatches.delete(data.batchId);
          }
        } else if (data.kind === "file-complete") {
          await handleIncomingFileComplete(data);
        } else if (data.kind === "file-saved") {
          const b = outgoingBatches.get(data.batchId);
          if (b) {
            const entry = b.files.get(data.fileId);
            if (entry) entry.savedConfirmed = Boolean(data.ok);
            const allDone = Array.from(b.files.values()).every(f => f.savedConfirmed);
            if (allDone) {
              b.ui.statusEl.textContent = "Saved by peer ✓";
              outgoingBatches.delete(data.batchId);
            } else if (!data.ok) {
              ErrorLogger.capture("FILE", `Peer reported save failure: ${data.error || "Unknown"}`, {
                batchId: data.batchId,
                fileId: data.fileId
              });
              b.ui.statusEl.textContent = `Peer save error: ${data.error || "Unknown"}`;
            }
          }
        }
      })
      .catch((err) => {
        ErrorLogger.capture("WEBRTC", "DataChannel message processing error", err);
      });
  };
}

// --- Connection & Call Requests ---
async function requestPqcConnection() {
  const peerEmail = $("peerEmailInput").value.trim();
  if (!peerEmail) return addSystemMessage("Enter or select a friend's Gmail address first.");
  if (!ws || ws.readyState !== WebSocket.OPEN) {
    ErrorLogger.warn("SIGNAL", `Connect clicked while signaling offline (state=${ws ? ws.readyState : "null"})`);
    addSystemMessage("Signaling server offline — reconnecting now. Try Connect again once the dot turns green.");
    showToast("Signaling reconnecting — please retry in a moment.");
    connectSignaling();
    return;
  }
  // Clean up any stale failed/closed peer connection before starting a fresh request
  if (pc && (pc.connectionState === "failed" || pc.connectionState === "closed" || pc.signalingState === "closed" || (dataChannel && dataChannel.readyState === "closed"))) {
    await terminateAllConnections(false);
  }
  activePeerEmail = peerEmail;
  const sent = sendSignal({ type: "connect-request", to: peerEmail, from: currentUser.email });
  if (sent) {
    addSystemMessage(`Requesting Secure PQC connection with ${getDisplayName(peerEmail)}...`);
  } else {
    addSystemMessage("Could not send connection request — signaling disconnected.");
  }
}

async function openPqcTextOffer(peerEmail) {
  const localPc = createPeerConnection(peerEmail);
  setupDataChannel(localPc.createDataChannel("chat"), "Chat");

  try {
    const pqcInit = await CryptoLayer.createHandshakeInit();
    if (pc !== localPc || localPc.signalingState === "closed") return;
    const offer = await localPc.createOffer();
    if (pc !== localPc || localPc.signalingState !== "stable") return;
    await localPc.setLocalDescription(offer);
    sendSignal({ type: "offer", to: peerEmail, from: currentUser.email, offer, mode: "text", pqcInit });
  } catch (err) {
    console.warn("Secure Comm: openPqcTextOffer failed:", localPc.signalingState, err?.name, err?.message);
    addSystemMessage(`Connection offer failed: ${err?.name || "Error"}`);
  }
}

async function requestAudioCall() {
  const peerEmail = $("peerEmailInput").value.trim();
  if (!peerEmail) return addSystemMessage("Enter or select a friend's Gmail address first.");
  if (!ws || ws.readyState !== WebSocket.OPEN) {
    ErrorLogger.warn("SIGNAL", "Call clicked while signaling offline");
    addSystemMessage("Signaling server offline — reconnecting now.");
    showToast("Signaling reconnecting — please retry in a moment.");
    connectSignaling();
    return;
  }
  await detectHardware();
  if (!hardwareState.hasMic) {
    addSystemMessage("Audio call unavailable: no microphone detected on this machine.");
    showToast("No microphone detected on this machine.");
    return;
  }
  activePeerEmail = peerEmail;
  sendSignal({ type: "call-request", to: peerEmail, from: currentUser.email });
  addSystemMessage(`Calling ${getDisplayName(peerEmail)} (waiting for approval)...`);
}

async function startAudioOffer(peerEmail) {
  const localPc = createPeerConnection(peerEmail);
  setupDataChannel(localPc.createDataChannel("chat"), "Audio Call");
  await startHistorySession(peerEmail, "Audio Call");
  if (pc !== localPc || localPc.signalingState === "closed") return;

  $("videoStage").classList.remove("hidden");
  $("audioOnlyPlaceholder").classList.remove("hidden");
  $("remoteVideo").classList.add("hidden");
  $("localVideo").classList.add("hidden");
  videoEnabled = false;
  $("camBtn").textContent = "Request Video";

  if (hardwareState.hasMic && permState.micAllowed) {
    try {
      localStream = await navigator.mediaDevices.getUserMedia({ audio: true, video: false });
      if (pc !== localPc || localPc.signalingState === "closed") return;
      localStream.getTracks().forEach(t => {
        const sender = localPc.addTrack(t, localStream);
        CryptoLayer.attachSenderTransform(sender);
      });
    } catch {
      addSystemMessage("Mic unavailable — joining audio receive-only.");
    }
  }
  try {
    const pqcInit = await CryptoLayer.createHandshakeInit();
    if (pc !== localPc || localPc.signalingState === "closed") return;
    const offer = await localPc.createOffer({ offerToReceiveAudio: true, offerToReceiveVideo: true });
    if (pc !== localPc || localPc.signalingState !== "stable") return;
    await localPc.setLocalDescription(offer);
    sendSignal({ type: "offer", to: peerEmail, from: currentUser.email, offer, mode: "audio", pqcInit });
  } catch (err) {
    console.warn("Secure Comm: startAudioOffer failed:", localPc.signalingState, err?.name, err?.message);
    addSystemMessage(`Audio call offer failed: ${err?.name || "Error"}`);
  }
}

async function enableVideoTrack(renegotiate) {
  if (!hardwareState.hasCam) {
    addSystemMessage("Video unavailable: no camera detected on this machine.");
    return;
  }
  if (!permState.camAllowed) {
    addSystemMessage("Enable Camera in the Mic/Cam popup first.");
    return;
  }
  try {
    const camStream = await navigator.mediaDevices.getUserMedia({ video: true });
    const videoTrack = camStream.getVideoTracks()[0];
    if (!localStream) localStream = new MediaStream();
    localStream.addTrack(videoTrack);
    $("localVideo").srcObject = localStream;
    $("localVideo").classList.remove("hidden");
    $("audioOnlyPlaceholder").classList.add("hidden");
    $("remoteVideo").classList.remove("hidden");
    const localPc = pc;
    if (!localPc || localPc.signalingState === "closed") return;
    const sender = localPc.addTrack(videoTrack, localStream);
    CryptoLayer.attachSenderTransform(sender);
    videoEnabled = true;
    $("camBtn").textContent = "Video On";
    await upgradeActiveSessionMode("Video Call");

    if (renegotiate && pc === localPc && localPc.signalingState === "stable") {
      const offer = await localPc.createOffer();
      if (pc !== localPc || localPc.signalingState !== "stable") return;
      await localPc.setLocalDescription(offer);
      sendSignal({ type: "offer", to: activePeerEmail, from: currentUser.email, offer, mode: "video-upgrade" });
    }
  } catch {
    addSystemMessage("Could not access camera.");
  }
}

// --- Consent Prompts ---
function showConsentPrompt(type, from) {
  pendingConsent = { type, from };
  const label = getDisplayName(from);
  if (type === "connect") {
    $("consentText").textContent = `${label} is trying to connect with you via Secure Post Quantum Encryption connection.`;
  } else if (type === "audio") {
    $("consentText").textContent = `${label} wants to start an Audio Call.`;
  } else if (type === "video") {
    $("consentText").textContent = `${label} wants to turn on Video.`;
  }
  $("consentBanner").classList.remove("hidden");
}

$("consentAllowBtn").addEventListener("click", async () => {
  if (!pendingConsent) return;
  const { type, from } = pendingConsent;
  pendingConsent = null;
  $("consentBanner").classList.add("hidden");

  if (type === "connect") {
    $("peerEmailInput").value = from;
    activePeerEmail = from;
    sendSignal({ type: "connect-response", to: from, from: currentUser.email, accepted: true });
    addSystemMessage(`Approved Secure PQC connection with ${getDisplayName(from)}...`);
  } else if (type === "audio") {
    $("peerEmailInput").value = from;
    activePeerEmail = from;
    sendSignal({ type: "call-response", to: from, from: currentUser.email, accepted: true });
  } else if (type === "video") {
    sendSignal({ type: "video-response", to: from, from: currentUser.email, accepted: true });
    await enableVideoTrack(false);
  }
});

$("consentDenyBtn").addEventListener("click", () => {
  if (!pendingConsent) return;
  const { type, from } = pendingConsent;
  pendingConsent = null;
  $("consentBanner").classList.add("hidden");
  const respType =
    type === "connect" ? "connect-response" : type === "audio" ? "call-response" : "video-response";
  sendSignal({ type: respType, to: from, from: currentUser.email, accepted: false });
});

async function handleSignal(msg) {
  if (msg.type === "hangup") {
    await terminateAllConnections(false);
    addSystemMessage(`${getDisplayName(msg.from)} ended the call/connection.`);
  } else if (msg.type === "connect-request") {
    showConsentPrompt("connect", msg.from);
  } else if (msg.type === "connect-response") {
    if (msg.accepted) {
      addSystemMessage(`${getDisplayName(msg.from)} approved the Secure PQC connection.`);
      await openPqcTextOffer(msg.from);
    } else {
      addSystemMessage(`${getDisplayName(msg.from)} denied the connection request.`);
    }
  } else if (msg.type === "call-request") {
    await detectHardware();
    if (!hardwareState.hasMic) {
      sendSignal({
        type: "call-response",
        to: msg.from,
        from: currentUser.email,
        accepted: false,
        reason: "Audio call capabilities (microphone) are not available on this device."
      });
      addSystemMessage(`Auto-declined audio call from ${getDisplayName(msg.from)} (no microphone detected).`);
      return;
    }
    showConsentPrompt("audio", msg.from);
  } else if (msg.type === "call-response") {
    if (msg.accepted) {
      addSystemMessage(`${getDisplayName(msg.from)} accepted the audio call.`);
      await startAudioOffer(msg.from);
    } else if (msg.reason) {
      addSystemMessage(`${getDisplayName(msg.from)}: ${msg.reason}`);
      showToast(`${getDisplayName(msg.from)}: Audio capabilities unavailable`);
    } else {
      addSystemMessage(`${getDisplayName(msg.from)} declined the audio call.`);
    }
  } else if (msg.type === "video-request") {
    await detectHardware();
    if (!hardwareState.hasCam) {
      sendSignal({
        type: "video-response",
        to: msg.from,
        from: currentUser.email,
        accepted: false,
        reason: "Video capabilities (camera) are not available on this device."
      });
      addSystemMessage(`Auto-declined video from ${getDisplayName(msg.from)} (no camera detected).`);
      return;
    }
    showConsentPrompt("video", msg.from);
  } else if (msg.type === "video-response") {
    if (msg.accepted) {
      addSystemMessage(`${getDisplayName(msg.from)} approved video.`);
      await enableVideoTrack(true);
    } else if (msg.reason) {
      addSystemMessage(`${getDisplayName(msg.from)}: ${msg.reason}`);
      showToast(`${getDisplayName(msg.from)}: Camera unavailable`);
    } else {
      addSystemMessage(`${getDisplayName(msg.from)} declined video.`);
    }
  } else if (msg.type === "offer") {
    $("peerEmailInput").value = msg.from;
    const isVideoUpgrade = msg.mode === "video-upgrade";
    let localPc = pc;

    if (isVideoUpgrade) {
      if (!localPc || localPc.signalingState === "closed") {
        addSystemMessage("Ignored video upgrade (no active peer connection).");
        return;
      }
      if (localPc.signalingState !== "stable") {
        console.warn("Secure Comm: video-upgrade offer arrived in state:", localPc.signalingState);
        return;
      }
    } else {
      localPc = createPeerConnection(msg.from);
    }

    const offerEpoch = pcEpoch;
    let pqcResp = null;
    if (msg.pqcInit) {
      try {
        pqcResp = await CryptoLayer.respondHandshake(msg.pqcInit);
      } catch (err) {
        addSystemMessage("Encryption handshake failed: " + err.message);
        return;
      }
      if (pc !== localPc || pcEpoch !== offerEpoch || localPc.signalingState === "closed") return;
    }

    if (!isVideoUpgrade && msg.mode === "audio") {
      await startHistorySession(msg.from, "Audio Call");
      if (pc !== localPc || pcEpoch !== offerEpoch || localPc.signalingState === "closed") return;
      $("videoStage").classList.remove("hidden");
      $("audioOnlyPlaceholder").classList.remove("hidden");
      if (hardwareState.hasMic && permState.micAllowed) {
        try {
          localStream = await navigator.mediaDevices.getUserMedia({ audio: true, video: false });
          if (pc !== localPc || pcEpoch !== offerEpoch || localPc.signalingState === "closed") return;
          localStream.getTracks().forEach(t => {
            const sender = localPc.addTrack(t, localStream);
            CryptoLayer.attachSenderTransform(sender);
          });
        } catch {}
      }
    }

    try {
      await localPc.setRemoteDescription(new RTCSessionDescription(msg.offer));
      if (pc !== localPc || pcEpoch !== offerEpoch || localPc.signalingState === "closed") return;
      if (pqcResp) updatePqcIndicator(true);
      await flushPendingIceCandidates(localPc);
      if (pc !== localPc || pcEpoch !== offerEpoch || localPc.signalingState !== "have-remote-offer") return;
      const answer = await localPc.createAnswer();
      if (pc !== localPc || pcEpoch !== offerEpoch || localPc.signalingState !== "have-remote-offer") return;
      await localPc.setLocalDescription(answer);
      sendSignal({ type: "answer", to: msg.from, from: currentUser.email, answer, pqcResp });
    } catch (err) {
      console.warn("Secure Comm: offer handling failed:", localPc.signalingState, err?.name, err?.message);
      addSystemMessage(`Offer failed (${localPc.signalingState}): ${err?.name || "Error"}`);
    }
  } else if (msg.type === "answer") {
    const localPc = pc;
    if (!localPc || localPc.signalingState === "closed") return;
    if (localPc.signalingState !== "have-local-offer") {
      console.warn("Secure Comm: ignoring answer in state:", localPc.signalingState);
      return;
    }
    const answerEpoch = pcEpoch;
    if (msg.pqcResp) {
      try {
        await CryptoLayer.finalizeHandshake(msg.pqcResp);
      } catch (err) {
        addSystemMessage("Encryption handshake failed: " + err.message);
        return;
      }
      if (pc !== localPc || pcEpoch !== answerEpoch || localPc.signalingState !== "have-local-offer") return;
    }
    try {
      await localPc.setRemoteDescription(new RTCSessionDescription(msg.answer));
      if (pc !== localPc || pcEpoch !== answerEpoch || localPc.signalingState === "closed") return;
      if (msg.pqcResp) updatePqcIndicator(true);
      await flushPendingIceCandidates(localPc);
    } catch (err) {
      console.warn("Secure Comm: answer handling failed:", localPc.signalingState, err?.name, err?.message);
      addSystemMessage(`Answer failed (${localPc.signalingState}): ${err?.name || "Error"}`);
    }
  } else if (msg.type === "ice") {
    if (!msg.candidate || !msg.candidate.candidate) return;
    const localPc = pc;
    if (hasRemoteDesc(localPc)) {
      try {
        await localPc.addIceCandidate(new RTCIceCandidate(msg.candidate));
      } catch (err) {
        console.warn("Secure Comm: skipped ICE candidate:", localPc.signalingState, err?.name, err?.message);
      }
    } else {
      pendingIceCandidates.push(msg.candidate);
    }
  }
}

// --- Call Controls ---
$("muteBtn").addEventListener("click", () => {
  if (!localStream) return;
  isMuted = !isMuted;
  localStream.getAudioTracks().forEach(t => (t.enabled = !isMuted));
  $("muteBtn").textContent = isMuted ? "Unmute" : "Mute";
});

$("camBtn").addEventListener("click", async () => {
  if (!activePeerEmail || !pc) return;
  await detectHardware();
  if (!hardwareState.hasCam) {
    addSystemMessage("Video unavailable: no camera detected on this machine.");
    showToast("No camera detected on this machine.");
    return;
  }
  if (!videoEnabled) {
    sendSignal({ type: "video-request", to: activePeerEmail, from: currentUser.email });
    addSystemMessage(`Requested video with ${getDisplayName(activePeerEmail)}...`);
  }
});

async function handleDisconnect() {
  await terminateAllConnections(true);
  addSystemMessage("Connection ended.");
}

$("hangupBtn").addEventListener("click", handleDisconnect);
$("disconnectBtn").addEventListener("click", handleDisconnect);
$("connectBtn").addEventListener("click", requestPqcConnection);
$("callBtn").addEventListener("click", requestAudioCall);

// --- Send Message + Typing Indicator ---
async function sendMessage() {
  const text = $("msgInput").value.trim();
  if (!text) return;
  if (!dataChannel || dataChannel.readyState !== "open" || !CryptoLayer.isReady()) {
    addSystemMessage("Encrypted session not established yet. Connect to a peer first.");
    return;
  }
  const id = crypto.randomUUID();
  const ts = new Date().toLocaleTimeString([], { hour: "2-digit", minute: "2-digit" });
  try {
    const payload = JSON.stringify({ kind: "chat", id, sender: currentUser.email, text });
    const encrypted = await CryptoLayer.encryptText(payload);
    dataChannel.send(encrypted);
    addChatMessage({ id, sender: currentUser.email, text, isMe: true });
    recordTranscriptMessage({ id, sender: currentUser.email, isMe: true, text, ts });
    $("msgInput").value = "";
    $("msgInput").focus();
  } catch (err) {
    addSystemMessage("Send failed: " + err.message);
  }
}

$("sendBtn").addEventListener("click", sendMessage);
$("msgInput").addEventListener("keydown", (e) => {
  if (e.key === "Enter") {
    sendMessage();
    return;
  }
  if (dataChannel && dataChannel.readyState === "open" && CryptoLayer.isReady() && !typingTimer) {
    const payload = JSON.stringify({ kind: "typing", sender: currentUser.email });
    CryptoLayer.encryptText(payload)
      .then(enc => {
        if (dataChannel && dataChannel.readyState === "open") dataChannel.send(enc);
      })
      .catch(() => {});
    typingTimer = setTimeout(() => { typingTimer = null; }, 1500);
  }
});

// --- Import Contacts (Google People API with Consent & Multi-Select) ---
function openContactsModal() {
  $("contactsErrorText").classList.add("hidden");
  $("contactsErrorText").textContent = "";
  $("contactsConsentStep").classList.remove("hidden");
  $("contactsPickerStep").classList.add("hidden");
  $("allowContactsBtn").disabled = false;
  $("allowContactsBtn").textContent = "Allow & Load Contacts";
  $("contactsModal").classList.remove("hidden");
}

function closeContactsModal() {
  $("contactsModal").classList.add("hidden");
}

function updateSelectedContactsUI() {
  const count = selectedContactEmails.size;
  $("contactsCountText").textContent = `${count} selected`;
  $("confirmImportBtn").textContent = `Import Selected (${count})`;
  $("confirmImportBtn").disabled = count === 0;

  const query = $("contactsSearchInput").value.trim().toLowerCase();
  const visible = fetchedContacts.filter(c =>
    !query || c.email.includes(query) || (c.name && c.name.toLowerCase().includes(query))
  );
  $("selectAllContactsChk").checked =
    visible.length > 0 && visible.every(c => selectedContactEmails.has(c.email));
}

function renderContactsPicker() {
  const list = $("contactsPickerList");
  list.innerHTML = "";
  const query = $("contactsSearchInput").value.trim().toLowerCase();
  const visible = fetchedContacts.filter(c =>
    !query || c.email.includes(query) || (c.name && c.name.toLowerCase().includes(query))
  );

  if (visible.length === 0) {
    list.innerHTML = '<div class="status-text">No contacts with email addresses found.</div>';
    updateSelectedContactsUI();
    return;
  }

  visible.forEach(c => {
    const row = document.createElement("label");
    row.className = "contact-pick-row";

    const chk = document.createElement("input");
    chk.type = "checkbox";
    chk.checked = selectedContactEmails.has(c.email);
    chk.onchange = () => {
      if (chk.checked) selectedContactEmails.add(c.email);
      else selectedContactEmails.delete(c.email);
      updateSelectedContactsUI();
    };

    const info = document.createElement("div");
    info.className = "contact-pick-info";

    const nameEl = document.createElement("span");
    nameEl.className = "contact-pick-name";
    nameEl.textContent = c.name || c.email;

    const emailEl = document.createElement("span");
    emailEl.className = "contact-pick-email";
    emailEl.textContent = c.email;

    info.append(nameEl, emailEl);
    row.append(chk, info);
    list.appendChild(row);
  });

  updateSelectedContactsUI();
}

$("importContactsBtn").addEventListener("click", openContactsModal);
$("cancelContactsBtn").addEventListener("click", closeContactsModal);
$("closeContactsModalBtn").addEventListener("click", closeContactsModal);

$("allowContactsBtn").addEventListener("click", () => {
  $("allowContactsBtn").disabled = true;
  $("allowContactsBtn").textContent = "Loading...";
  $("contactsErrorText").classList.add("hidden");

  chrome.runtime.sendMessage({ type: "FETCH_GOOGLE_CONTACTS" }, (res) => {
    if (!res?.ok) {
      $("allowContactsBtn").disabled = false;
      $("allowContactsBtn").textContent = "Allow & Load Contacts";
      $("contactsErrorText").textContent =
        "Could not load contacts: " + (res?.error || "Permission denied") +
        " (Make sure Google People API is enabled in your Google Cloud project.)";
      $("contactsErrorText").classList.remove("hidden");
      return;
    }

    fetchedContacts = res.contacts || [];
    selectedContactEmails = new Set();
    $("contactsSearchInput").value = "";
    $("contactsConsentStep").classList.add("hidden");
    $("contactsPickerStep").classList.remove("hidden");
    renderContactsPicker();
  });
});

$("contactsSearchInput").addEventListener("input", renderContactsPicker);

$("selectAllContactsChk").addEventListener("change", () => {
  const query = $("contactsSearchInput").value.trim().toLowerCase();
  const visible = fetchedContacts.filter(c =>
    !query || c.email.includes(query) || (c.name && c.name.toLowerCase().includes(query))
  );
  if ($("selectAllContactsChk").checked) {
    visible.forEach(c => selectedContactEmails.add(c.email));
  } else {
    visible.forEach(c => selectedContactEmails.delete(c.email));
  }
  renderContactsPicker();
});

$("confirmImportBtn").addEventListener("click", async () => {
  let addedCount = 0;
  fetchedContacts.forEach(c => {
    if (!selectedContactEmails.has(c.email)) return;
    if (!importedContacts.includes(c.email)) {
      importedContacts.push(c.email);
    }
    if (c.name && !nicknames[c.email]) {
      nicknames[c.email] = c.name;
    }
    addedCount++;
  });
  await persistHistory();
  closeContactsModal();
  showToast(`Imported ${addedCount} contact${addedCount === 1 ? "" : "s"}!`);
  addSystemMessage(`Imported ${addedCount} contact${addedCount === 1 ? "" : "s"} into Secure Comm.`);
});


// --- Diagnostic Error Log Viewer, Copy & Consent-Gated Send to Developer ---
function getDiagnosticContext() {
  return {
    mode: isStandaloneWindow ? "Standalone Window" : "Chrome Side Panel",
    wsState: ws ? ["CONNECTING", "OPEN", "CLOSING", "CLOSED"][ws.readyState] : "null",
    pcState: pc ? pc.connectionState : "none",
    iceState: pc ? pc.iceConnectionState : "none",
    sigState: pc ? pc.signalingState : "none",
    sctpMaxMsg: pc?.sctp?.maxMessageSize ?? "unknown",
    dcState: dataChannel ? dataChannel.readyState : "none",
    dcBuffered: dataChannel ? dataChannel.bufferedAmount : "n/a",
    cryptoSuite: CryptoLayer.getSuite() || "None"
  };
}

function updateErrorIndicators() {
  const total = ErrorLogger.getCount();
  const errCount = ErrorLogger.getErrorCount();
  const badgeBtn = $("errorBadgeBtn");
  const badgeCnt = $("errorBadgeCount");
  const menuBtn = $("menuErrorsBtn");
  const modalCnt = $("errorModalCount");
  const consentChk = $("errorConsentChk");

  if (badgeBtn && badgeCnt) {
    badgeCnt.textContent = String(errCount || total);
    if (errCount > 0) badgeBtn.classList.remove("hidden");
    else badgeBtn.classList.add("hidden");
  }
  if (menuBtn) {
    menuBtn.textContent = total > 0 ? `Errors (${total})` : "Errors";
  }
  if (modalCnt) {
    modalCnt.textContent = `${total} ${total === 1 ? "entry" : "entries"} (${errCount} error${errCount === 1 ? "" : "s"})`;
  }
  if (consentChk) {
    consentChk.checked = ErrorLogger.getConsent().allowedToSend;
  }
  if (!$("errorsModal").classList.contains("hidden")) {
    renderErrorLogList();
  }
}

function renderErrorLogList() {
  const list = $("errorLogList");
  if (!list) return;
  list.innerHTML = "";
  const items = ErrorLogger.getEntries().slice().reverse(); // Newest first
  if (items.length === 0) {
    list.innerHTML = '<div class="status-text" style="font-size:11px;">No errors or warnings recorded.</div>';
    return;
  }
  items.forEach(e => {
    const card = document.createElement("div");
    card.className = e.level === "WARN" ? "err-item warn" : "err-item";

    const top = document.createElement("div");
    top.className = "err-top";
    const tag = document.createElement("span");
    tag.className = "err-tag";
    tag.textContent = `${e.level} • ${e.source}`;
    const ts = document.createElement("span");
    ts.textContent = new Date(e.ts).toLocaleString();
    top.append(tag, ts);

    const msg = document.createElement("div");
    msg.className = "err-msg";
    msg.textContent = e.message;

    card.append(top, msg);
    if (e.details) {
      const det = document.createElement("div");
      det.className = "err-detail";
      det.textContent = e.details;
      card.appendChild(det);
    }
    list.appendChild(card);
  });
}

function openErrorsModal() {
  $("errorConsentBanner").classList.add("hidden");
  updateErrorIndicators();
  renderErrorLogList();
  $("errorsModal").classList.remove("hidden");
}

async function copyErrorReportToClipboard(reportText) {
  try {
    await navigator.clipboard.writeText(reportText);
    return true;
  } catch {
    return false;
  }
}

async function submitErrorReportToDeveloper() {
  const report = ErrorLogger.formatReport(getDiagnosticContext());

  // 1. Optional direct HTTPS webhook if configured in config.js
  if (DEVELOPER_REPORT_ENDPOINT) {
    try {
      const res = await fetch(DEVELOPER_REPORT_ENDPOINT, {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({
          version: EXTENSION_VERSION,
          generatedAt: new Date().toISOString(),
          report,
          entries: ErrorLogger.getEntries()
        })
      });
      if (!res.ok) throw new Error(`HTTP ${res.status}`);
      showToast("Diagnostic error report sent to developer!");
      addSystemMessage("Diagnostic error report submitted to developer.");
      return;
    } catch (err) {
      showToast("Direct send failed — opening fallback issue report.");
      ErrorLogger.warn("REPORT", "DEVELOPER_REPORT_ENDPOINT failed", err);
    }
  }

  // 2. Optional mailto: if DEVELOPER_REPORT_EMAIL is configured in config.js
  if (DEVELOPER_REPORT_EMAIL) {
    const subj = encodeURIComponent(`Secure Comm v${EXTENSION_VERSION} Error Report (${ErrorLogger.getErrorCount()} errors)`);
    const copied = await copyErrorReportToClipboard(report);
    const bodyText = report.length <= 1500
      ? report
      : "The full diagnostic error report has been copied to your clipboard. Please paste it here before sending.";
    chrome.tabs.create({ url: `mailto:${DEVELOPER_REPORT_EMAIL}?subject=${subj}&body=${encodeURIComponent(bodyText)}` });
    showToast(copied ? "Report copied — paste into email if truncated." : "Opened email draft for developer.");
    return;
  }

  // 3. Default: GitHub Issues on LiquidSkyLLC/p2pcomm
  const title = encodeURIComponent(`[v${EXTENSION_VERSION}] Diagnostic Error Report (${ErrorLogger.getErrorCount()} errors)`);
  const copied = await copyErrorReportToClipboard(report);
  let issueUrl;
  if (report.length <= 5500) {
    issueUrl = `${GITHUB_ISSUES_NEW_URL}?title=${title}&body=${encodeURIComponent("```text\n" + report + "\n```")}`;
    showToast("Opened pre-filled GitHub issue report!");
  } else {
    issueUrl = `${GITHUB_ISSUES_NEW_URL}?title=${title}&body=${encodeURIComponent("Diagnostic report was copied to clipboard (too long for URL). Paste below:\n\n```text\n(paste here)\n```")}`;
    showToast(copied ? "Report copied! Paste into the GitHub issue page." : "Opened GitHub issue page — click Copy Errors to paste.");
  }
  chrome.tabs.create({ url: issueUrl });
}

function requestSendErrorsWithConsent() {
  if (ErrorLogger.getConsent().allowedToSend) {
    submitErrorReportToDeveloper();
  } else {
    $("sendConsentModal").classList.remove("hidden");
  }
}

$("errorBadgeBtn").addEventListener("click", openErrorsModal);
$("menuErrorsBtn").addEventListener("click", () => {
  $("menuBar").classList.add("hidden");
  openErrorsModal();
});
$("closeErrorsModalBtn").addEventListener("click", () => $("errorsModal").classList.add("hidden"));

$("errorConsentChk").addEventListener("change", async (e) => {
  const allowed = Boolean(e.target.checked);
  await ErrorLogger.setConsent({ allowedToSend: allowed });
  showToast(allowed ? "Sending error reports enabled." : "Sending error reports disabled.");
});

$("copyErrorsBtn").addEventListener("click", async () => {
  const report = ErrorLogger.formatReport(getDiagnosticContext());
  const ok = await copyErrorReportToClipboard(report);
  if (ok) {
    showToast("Error report copied to clipboard!");
  } else {
    prompt("Copy the diagnostic error report below:", report);
  }
});

$("downloadErrorsBtn").addEventListener("click", () => {
  const report = ErrorLogger.formatReport(getDiagnosticContext());
  const blob = new Blob([report], { type: "text/plain;charset=utf-8" });
  const url = URL.createObjectURL(blob);
  const a = document.createElement("a");
  a.href = url;
  a.download = `secure-comm-errors-v${EXTENSION_VERSION}.txt`;
  a.click();
  setTimeout(() => URL.revokeObjectURL(url), 5000);
  showToast(`Saved secure-comm-errors-v${EXTENSION_VERSION}.txt`);
});

$("clearErrorsBtn").addEventListener("click", () => {
  ErrorLogger.clear();
  chrome.runtime.sendMessage({ type: "CLEAR_BG_ERRORS" }).catch?.(() => {});
  renderErrorLogList();
  updateErrorIndicators();
  showToast("Error log cleared.");
});

$("sendErrorsBtn").addEventListener("click", requestSendErrorsWithConsent);

// Consent modal buttons
$("cancelSendConsentBtn").addEventListener("click", async () => {
  $("sendConsentModal").classList.add("hidden");
  await ErrorLogger.setConsent({ allowedToSend: false, promptDismissed: true });
  showToast("Error log was NOT sent.");
});

$("confirmSendConsentBtn").addEventListener("click", async () => {
  $("sendConsentModal").classList.add("hidden");
  await ErrorLogger.setConsent({ allowedToSend: true, promptDismissed: true });
  $("errorConsentChk").checked = true;
  await submitErrorReportToDeveloper();
});

// Inline Error Consent Banner buttons
$("errBannerViewBtn").addEventListener("click", openErrorsModal);
$("errBannerDismissBtn").addEventListener("click", async () => {
  errorBannerDismissedThisSession = true;
  $("errorConsentBanner").classList.add("hidden");
  await ErrorLogger.setConsent({ promptDismissed: true });
});
$("errBannerSendBtn").addEventListener("click", async () => {
  $("errorConsentBanner").classList.add("hidden");
  await ErrorLogger.setConsent({ allowedToSend: true, promptDismissed: true });
  await submitErrorReportToDeveloper();
});

ErrorLogger.onChange(() => updateErrorIndicators());
ErrorLogger.onNewError((entry, consent) => {
  updateErrorIndicators();
  // Ask the user once if they allow sending diagnostic errors to the developer (never auto-send!)
  if (!consent.allowedToSend && !consent.promptDismissed && !errorBannerDismissedThisSession) {
    $("errorConsentText").textContent =
      `Error logged (${entry.source}): "${entry.message.slice(0, 72)}". Do you allow sending error logs to the developer?`;
    $("errorConsentBanner").classList.remove("hidden");
  }
});

updateErrorIndicators();


// --- Executable File Open Confirmation Dialog ---
$("cancelOpenFileBtn").addEventListener("click", () => {
  pendingOpenConfirm = null;
  $("openFileConfirmModal").classList.add("hidden");
});

$("confirmOpenFileBtn").addEventListener("click", () => {
  const target = pendingOpenConfirm;
  pendingOpenConfirm = null;
  $("openFileConfirmModal").classList.add("hidden");
  if (target) {
    // Runs synchronously inside click gesture so chrome.downloads.open() is permitted
    invokeChromeDownloadsOpen(target.downloadId, target.fileName);
  }
});

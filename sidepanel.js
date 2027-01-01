import { CryptoLayer, CryptoEncoding } from "./crypto-hook.js";
import { packAndSignFiles, verifyAndUnpackArchive } from "./sc-archive.js";
import { Vault } from "./vault.js";
import { ErrorLogger } from "./error-logger.js";
import {
  DEFAULT_SIGNALING_URL,
  EXTENSION_VERSION,
  GITHUB_DOWNLOAD_URL,
  GITHUB_RELEASES_API,
  GITHUB_ISSUES_NEW_URL,
  DEVELOPER_REPORT_EMAIL,
  DEVELOPER_REPORT_ENDPOINT,
  AUTH_OTP_ENDPOINT
} from "./config.js";

ErrorLogger.init();

document.addEventListener("click", (e) => {
  const el = e.target?.closest?.("button, a, [role=button]");
  if (!el) return;
  ErrorLogger.logAction("UI_CLICK", el.id || el.className || el.tagName, {
    label: (el.textContent || "").trim().slice(0, 60),
    disabled: Boolean(el.disabled),
    activePeerEmail: activePeerEmail || null,
    activeGroupId: activeGroupId || null
  });
}, true);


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
let wsKeepaliveTimer = null;
let wsConsecutiveDrops = 0;
let wsLastErrorLogTs = 0;
let wsSuppressedErrors = 0;
let wsLastCloseLogTs = 0;
let wsSuppressedCloses = 0;
let wsConnectAttemptTs = 0;
const WS_LOG_THROTTLE_MS = 60000; // Coalesce repeated 1006/readyState=3 logs to 1 per minute
const WS_KEEPALIVE_INTERVAL_MS = 25000;
const PRESENCE_TIMEOUT_MS = 7500;
const REQUEST_TIMEOUT_MS = 30000; // 30-second timeout for connect/call requests
const RELAY_POLL_INTERVAL_MS = 60000;
let pendingOutgoingRequest = null; // { peerEmail, reqType, sentAt, timer }
let incomingConsentTimer = null; // Check every 1 minute if offline peer is connected
const RELAY_MAX_VOICE_SEC = 120;
const pendingPresenceProbes = new Map(); // probeId -> { peerEmail, resolve, timer }
let pendingRelayMessages = []; // Encrypted-at-rest array of outgoing pending relay messages
const outgoingRelayKeyPairs = new Map(); // relayId -> CryptoKeyPair (ephemeral ECDH-P384)
const incomingRelayKeys = new Map();     // relayId -> { aesKey, meta }
let relayPollTimer = null;
let relayComposerTargetEmail = null;
let relayComposerMode = "text";
let relayMediaRecorder = null;
let relayRecChunks = [];
let relayRecTimerId = null;
let relayRecStartTs = 0;
let relayRecordedAudioB64 = null;
let relayRecordedAudioMime = "audio/webm";
let relayRecordedDurationSec = 0;
let relayAttachedFile = null; // { name, size, type, dataB64 }
const pendingRelayFileTransfers = new Map(); // relayId -> { to, from, file, meta }
const DND_DURATION_MS = 60 * 60 * 1000; // 60 minutes
let dndUntil = 0;
let dndAutoDisableTimer = null;
const SOFT_PING_INTERVAL_MS = 5000;  // Soft-ping contacts every 5s for near-instant online/offline updates
const PRESENCE_STALE_MS = 12000;     // Mark offline after ~2 missed soft-pings (12s)
let softPingTimer = null;
const onlineContacts = new Map(); // emailLower -> { online: true, dnd: boolean, ts: number }
let p2pHeartbeatTimer = null;
let p2pDisconnectTimer = null;
let lastPeerActivityTs = 0;
const P2P_PING_INTERVAL_MS = 4000;
const P2P_TIMEOUT_MS = 45000;


let activePeerDeviceId = null;
const myDeviceId = (() => {
  const ua = navigator.userAgent || "";
  const isIPad = /iPad/i.test(ua) || (navigator.platform === "MacIntel" && navigator.maxTouchPoints > 1);
  const isPhone = /iPhone|Android.*Mobile|Mobile/i.test(ua);
  const kind = isPhone ? "Mobile" : isIPad ? "iPad" : /Mac/i.test(ua) ? "Mac" : /Win/i.test(ua) ? "Windows" : "Desktop";
  const rand = (crypto?.randomUUID ? crypto.randomUUID().slice(0, 6) : Math.random().toString(36).slice(2, 8));
  return `${kind}-${rand}`;
})();
const myDeviceLabel = (() => {
  const ua = navigator.userAgent || "";
  if (/iPhone/i.test(ua)) return "iPhone";
  if (/iPad/i.test(ua) || (navigator.platform === "MacIntel" && navigator.maxTouchPoints > 1)) return "iPad";
  if (/Android.*Mobile|Mobile/i.test(ua)) return "Mobile Phone";
  if (/Mac/i.test(ua)) return "Mac Laptop/Desktop";
  if (/Win/i.test(ua)) return "Windows PC";
  return "Desktop";
})();
const knownSameAccountDevices = new Map();
let reportKindPending = "errors";

let currentUser = null, activePeerEmail = null;
let pendingEmailOtp = null; // { email, code, expiresAt, remoteVerified }
let nonGmailAccountHistory = []; // [{ email, authMethod, methodType, lastLogin }]
let selectedContactChipEmail = null;
let pendingIceCandidates = [];
let signalQueue = Promise.resolve();
let dcMessageQueue = Promise.resolve();
let cipherEpoch = 0;
let cipherHandshakeDone = false;
let lastHandshakeNonce = null;
const processedHandshakeNonces = new Set();
let originatorCipher = null;

let pcEpoch = 0;
let dcEpoch = 0;
let errorBannerDismissedThisSession = false;
let inCall = false;
let isMuted = false;
let videoEnabled = false;
let videoRequestPending = false;
let remoteVideoActive = false;
let pendingLocalAudioTrack = null;
let pendingLocalVideoTrack = null;
const boundRemoteTracks = new WeakSet();
let pendingConsent = null;
const MSG_STATUS_RANK = { sent: 1, received: 2, read: 3 };
const MSG_STATUS_DISPLAY = {
  sent: { text: "✓ Sent", title: "Sent over encrypted channel" },
  received: { text: "✓✓ Received", title: "Received and decrypted by peer" },
  read: { text: "✓✓ Read", title: "Read by peer" }
};
const pendingUnreadPeerIds = new Set();
let readReceiptScrollTimer = null;
let typingTimer = null, remoteTypingTimer = null;
let permState = { micAllowed: false, camAllowed: false };
let hardwareState = { hasMic: false, hasCam: false };

let nicknames = {};
let callHistory = [];
let importedContacts = [];
let savedGroups = [];
let activeGroupId = null;
const peerSessions = new Map();
const peerConnections = new Map(); // peerLower -> { pc, dc, epoch, ready, peerEmail, lastActivityTs }
let activeSessionId = null;
let activeSessionTranscript = null;
let vaultCheckpointTimer = null;
let vaultCheckpointDirty = false;
let activeDriveFileId = null;

// File transfer state
const outgoingBatches = new Map(); // batchId -> { files: Map<fileId, File>, cancelled, cardEl }
const incomingBatches = new Map(); // batchId -> { sender, files: Map<fileId, state>, dirHandle, cardEl }
let activeOutgoingSending = false;
let isCallOriginator = false;
let lastLocalCipherScores = {};
let lastPeerCipherScores = {};
let lastFastestCipher = "AES-GCM-256";
let pendingFileSendList = null;
let bgBenchmarkDoneEpoch = -1;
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
  if (document.hidden) {
    if (Vault.isVaultUnlocked()) handleLockVault(true);
  } else {
    flushPendingReadReceipts();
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
  const prm = await Vault.getLocal("pendingRelayMessages", null);
  if (Array.isArray(prm)) pendingRelayMessages = prm;
  const ngHist = await Vault.getLocal("nonGmailAccountHistory", null);
  if (Array.isArray(ngHist)) nonGmailAccountHistory = ngHist;
  const grps = await Vault.getLocal("savedGroups", null);
  if (Array.isArray(grps)) { savedGroups = grps; renderGroupsBar(); }
  const rse = await Vault.getLocal("ringSoundEnabled", true);
  ringSoundEnabled = rse !== false;
  updateRingSoundBtnUI();
  syncCipherSelectUI(CryptoLayer.getFileCipher ? CryptoLayer.getFileCipher() : null);
  renderNonGmailHistory();
  const savedDndUntil = await Vault.getLocal("dndUntil", 0);
  if (typeof savedDndUntil === "number" && savedDndUntil > Date.now()) {
    enableDndUntil(savedDndUntil, true);
  } else {
    updateDndUI();
  }

  await ErrorLogger.attachPersistence({
    load: (k, fb) => Vault.getLocal(k, fb),
    save: (k, v) => Vault.setLocal(k, v)
  });
  chrome.runtime.sendMessage({ type: "GET_BG_ERRORS" }, (res) => {
    if (res?.ok && Array.isArray(res.errors)) {
      res.errors.forEach(entry => ErrorLogger.ingestRemote(entry));
    }
  });

  // Automatic Login: stay signed in and auto-connect unless the user manually signed out
  try {
    const savedUser = await Vault.getLocal("savedUser", null);
    const autoResumeOnce = await Vault.getLocal("autoResumeOnce", false);
    const manualLogout = await Vault.getLocal("manualLogout", false);
    if (savedUser && savedUser.email && (shouldAutoLogin || autoResumeOnce || !manualLogout)) {
      if (autoResumeOnce) await Vault.removeLocal("autoResumeOnce").catch(() => {});
      currentUser = savedUser;
      await enterApp();
    }
  } catch (authErr) {
    ErrorLogger.warn("AUTH", "Auto-login skipped after storage error", authErr);
  }
})();

async function handlePopOutOrDock() {
  await storageReadyPromise;
  const bounds = await Vault.getLocal("standaloneBounds", null);
  if (!isStandaloneWindow) {
    const wasLoggedIn = Boolean(currentUser);
    await terminateAllConnections(true, false);
    await new Promise((r) => setTimeout(r, 120));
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
    await terminateAllConnections(true, false);
    await new Promise((r) => setTimeout(r, 120));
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

  syncCallButtonsUI();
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
  const wasNearBottom = (log.scrollHeight - log.scrollTop - log.clientHeight) <= 28;
  const line = document.createElement("div");
  line.className = "sig-line";
  const ts = formatDateTime(new Date());
  line.textContent = `[${ts}] ${text}`;
  line.title = line.textContent;
  log.appendChild(line);
  if (wasNearBottom) {
    log.scrollTop = log.scrollHeight;
  }
  recordTranscriptEvent(text);
  ErrorLogger.logAction("STATUS", text);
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
$("closeAboutModalBtn").addEventListener("click", () => {
  $("aboutModal").classList.add("hidden");
  $("instructionsPanel")?.classList.add("hidden");
});
if ($("openInstructionsBtn") && $("instructionsPanel")) {
  $("openInstructionsBtn").addEventListener("click", () => {
    $("instructionsPanel").classList.toggle("hidden");
  });
}


function setUpdateAvailableFlag(available, remoteTag = "") {
  const updBtn = $("menuUpdatesBtn");
  const toggleBtn = $("menuToggleBtn");
  if (available) {
    if (updBtn) {
      updBtn.classList.add("update-available");
      updBtn.textContent = remoteTag ? `Updates (v${remoteTag})` : "Updates (!)";
    }
    if (toggleBtn) toggleBtn.classList.add("update-available");
  } else {
    if (updBtn) {
      updBtn.classList.remove("update-available");
      updBtn.textContent = "Updates";
    }
    if (toggleBtn) toggleBtn.classList.remove("update-available");
  }
}

async function checkForUpdatesSilently() {
  try {
    const res = await fetch(`${GITHUB_RELEASES_API}?_=${Date.now()}`, { cache: "no-store", headers: { Accept: "application/vnd.github+json" } });
    if (!res.ok) return;
    const data = await res.json();
    const release = Array.isArray(data) ? data.find(r => !r.draft) : data;
    if (!release) return;
    const remoteTag = (release.tag_name || "").replace(/^v/i, "");
    if (remoteTag && compareVersions(remoteTag, EXTENSION_VERSION) > 0) {
      setUpdateAvailableFlag(true, remoteTag);
      addSystemMessage(`New Secure Comm build available: v${remoteTag} (click Menu → Updates).`);
    } else {
      setUpdateAvailableFlag(false);
    }
  } catch {}
}
setTimeout(checkForUpdatesSilently, 3000);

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
    const res = await fetch(`${GITHUB_RELEASES_API}?_=${Date.now()}`, {
      cache: "no-store",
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
      setUpdateAvailableFlag(true, remoteTag);
      $("updateStatusText").textContent =
        `Update available: v${remoteTag}${preLabel} (you have v${EXTENSION_VERSION}). Download the ZIP, replace your extension files, and click Reload.`;
      $("updateActions").classList.remove("hidden");
    } else {
      setUpdateAvailableFlag(false);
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
  broadcastPresenceOffline();
  // Keep savedUser intact on Quit so automatic login resumes next launch (log out only on manual Sign Out)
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
    ErrorLogger.logAction("SIGNAL_OUT", payload?.type || "unknown", {
      to: payload?.to || null,
      from: payload?.from || null,
      email: payload?.email || null,
      deviceId: payload?.deviceId || null,
      deviceLabel: payload?.deviceLabel || null,
      mode: payload?.mode || null,
      batchId: payload?.batchId || null,
      callId: payload?.callId || null,
      groupId: payload?.groupId || null
    });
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

function recordTranscriptStatus(id, status) {
  if (!activeSessionTranscript || !MSG_STATUS_RANK[status]) return;
  const m = activeSessionTranscript.messages.find(x => x.id === id);
  if (m) {
    const curRank = MSG_STATUS_RANK[m.status] || 0;
    if (MSG_STATUS_RANK[status] > curRank) {
      m.status = status;
      vaultCheckpointDirty = true;
    }
  }
}

function recordTranscriptEdit(id, newText, editedAt = null) {
  if (!activeSessionTranscript) return;
  const m = activeSessionTranscript.messages.find(x => x.id === id);
  if (m) {
    m.text = newText;
    m.edited = true;
    if (editedAt) m.editedAt = editedAt;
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
    container.innerHTML = '<span class="status-text" style="font-size:11px;">No contacts yet — enter any email address above or click Import Contacts.</span>';
    return;
  }

  orderedEmails.forEach(email => {
    const chip = document.createElement("span");
    const connected = isPeerConnected(email);
    const selected = selectedContactChipEmail && selectedContactChipEmail.toLowerCase() === email.toLowerCase();
    const presence = onlineContacts.get(email.toLowerCase());
    const isOnline = Boolean(presence && presence.online && Date.now() - presence.ts < PRESENCE_STALE_MS);
    const isPeerDnd = Boolean(isOnline && presence.dnd);

    if (connected) {
      chip.className = "chip connected";
    } else if (selected) {
      chip.className = isOnline ? "chip selected online" : "chip selected";
    } else if (isOnline) {
      chip.className = isPeerDnd ? "chip online dnd-peer" : "chip online";
    } else {
      chip.className = "chip";
    }

    if (connected) {
      const dot = document.createElement("span");
      dot.className = "chip-dot";
      chip.appendChild(dot);
    } else if (isOnline) {
      const dot = document.createElement("span");
      dot.className = isPeerDnd ? "chip-dot dnd-dot" : "chip-dot online-dot";
      chip.appendChild(dot);
    }

    const nameSpan = document.createElement("span");
    nameSpan.className = "chip-name";
    nameSpan.textContent = isPeerDnd ? `${getDisplayName(email)} (DND)` : getDisplayName(email);
    nameSpan.title = connected
      ? `Connected to ${email}`
      : isPeerDnd
      ? `${email} — Online (Do Not Disturb)`
      : isOnline
      ? `${email} — Online (click to select, then Connect or Call)`
      : `${email} — Offline (click to select)`;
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

  const isPassphraseOnly = meta.mode === "passphrase-only" || meta.biometricBound === false;
  $("vaultLockedSummary").textContent =
    `Encrypted sessions are backed up to your Google Drive (${meta.publicBundle.alg}). ` +
    (isPassphraseOnly
      ? `Enter your Vault passphrase to unlock, view, or export.`
      : `Verify with biometrics or your Vault passphrase to unlock.`) +
    (queue.length > 0 ? ` (${queue.length} queued locally for upload.)` : "");

  if (meta.prfWrap && !isPassphraseOnly) {
    $("vaultUnlockPassphrase").classList.add("hidden");
    $("vaultUnlockBtn").textContent = "Unlock with Biometrics";
  } else {
    $("vaultUnlockPassphrase").classList.remove("hidden");
    $("vaultUnlockBtn").textContent = isPassphraseOnly ? "Unlock Vault" : "Unlock with Biometrics";
  }
  $("vaultLockedStep").classList.remove("hidden");
}

async function openSessionVaultModal() {
  if (!currentUser?.email) return showToast("Sign in first to open your Session Vault.");
  if (currentUser.authType === "non-gmail-2fa") {
    return showToast("Google Drive Session Vault requires Sign in with Google.", 3600);
  }
  $("historyModal").classList.remove("hidden");
  handleLockVault(true); // Always require fresh biometrics when opening Vault
  await showVaultLockedView();
}

if ($("openLogBtn")) $("openLogBtn").addEventListener("click", openSessionVaultModal);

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
    const modeNote = res.meta?.mode === "passphrase-only" ? " (Passphrase mode)" : "";
    showToast(res.imported ? `Existing Drive Vault imported${modeNote}!` : `Google Drive Vault enabled${modeNote}!`);
    await loadAndRenderUnlockedVault(true);
  } catch (err) {
    if (err.code === "PASSPHRASE_REQUIRED") {
      errEl.textContent = "Biometrics are unavailable on this machine. Enter an 8+ character Vault passphrase above to set up your encrypted Vault.";
    } else {
      errEl.textContent = err.message;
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
    const metaNow = currentUser?.email ? await Vault.getVaultMeta(currentUser.email) : null;
    const pwOnly = metaNow && (metaNow.mode === "passphrase-only" || metaNow.biometricBound === false);
    $("vaultUnlockBtn").textContent = pwOnly ? "Unlock Vault" : "Unlock with Biometrics";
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

async function verifyVaultActionIfBiometricBound() {
  if (!currentUser?.email) return false;
  const meta = await Vault.getVaultMeta(currentUser.email);
  if (!meta || meta.mode === "passphrase-only" || meta.biometricBound === false) {
    // Passphrase-only legacy mode: Vault is already unlocked in RAM (auto-locks in 2 min)
    return Vault.isVaultUnlocked();
  }
  await Vault.verifyBiometric(null);
  return true;
}

async function openDecryptedSessionViewer(session) {
  try {
    const ok = await verifyVaultActionIfBiometricBound();
    if (!ok) return;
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
        const statusLabel = item.isMe && item.status && MSG_STATUS_DISPLAY[item.status]
          ? ` [${MSG_STATUS_DISPLAY[item.status].text}]`
          : "";
        line.textContent = `[${item.ts || ""}] ${who}: ${item.text}${suffix}${statusLabel}`;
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
    const ok = await verifyVaultActionIfBiometricBound();
    if (!ok) return;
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
    const ok = await verifyVaultActionIfBiometricBound();
    if (!ok) return;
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
  const attachBtn = $("attachFileBtn");
  const connected = Boolean(activePeerEmail && isPeerConnected(activePeerEmail));
  if (attachBtn) attachBtn.disabled = !connected;

  if (connected && activeSessionTranscript) {
    activeSessionTranscript.cryptoSuite = CryptoLayer.getSuite();
    activeSessionTranscript.fingerprint = CryptoLayer.getFingerprint();
  }
  renderHistoryChips();
  syncConnectionStatusStrip();
  if (typeof syncCallButtonsUI === "function") syncCallButtonsUI();
}

function setPqcRekeying(active, labelText = "rekeying...") {
  const el = $("pqcStatusIndicator");
  const label = $("pqcStatusLabel");
  if (!el || !label) return;
  if (active) {
    el.classList.remove("secured");
    el.classList.add("rekeying");
    label.textContent = labelText;
  } else {
    el.classList.remove("rekeying");
    if (typeof syncCipherSelectUI === "function") syncCipherSelectUI(CryptoLayer.getFileCipher ? CryptoLayer.getFileCipher() : null);
  }
}


function syncConnectionStatusStrip() {
  const strip = $("connectionStatusStrip");
  const dot = $("connectionStatusDot");
  const textEl = $("connectionStatusText");
  const cipherEl = $("connectionStatusCipher");
  if (!strip || !textEl || !cipherEl) return;

  const activeCipher = (CryptoLayer.getFileCipher ? CryptoLayer.getFileCipher() : null) || "ML-KEM-1024+AES-GCM-256";
  cipherEl.textContent = activeCipher;
  cipherEl.title = `Active cipher: ${activeCipher}`;

  const meLower = String(currentUser?.email || "").trim().toLowerCase();
  const peerSet = new Set();

  if (typeof ConferenceMesh !== "undefined" && ConferenceMesh?.getRemotePeers) {
    ConferenceMesh.getRemotePeers().forEach(p => { if (p && p !== meLower) peerSet.add(p); });
  }
  const openChs = typeof getOpenPeerChannels === "function" ? getOpenPeerChannels() : [];
  openChs.forEach(c => {
    const em = String(c?.email || "").trim().toLowerCase();
    if (em && em !== meLower) peerSet.add(em);
  });
  if (Array.isArray(activeGroupCallParticipants)) {
    activeGroupCallParticipants.forEach(p => {
      const em = String(p || "").trim().toLowerCase();
      if (em && em !== meLower) peerSet.add(em);
    });
  }
  if (activePeerEmail && isPeerConnected(activePeerEmail)) {
    const em = String(activePeerEmail).trim().toLowerCase();
    if (em && em !== meLower) peerSet.add(em);
  }

  const allPeers = Array.from(peerSet);
  if (allPeers.length > 0) {
    const labels = allPeers.map(em => {
      const disp = getDisplayName(em);
      return disp.toLowerCase() !== em ? `${disp} (${em})` : em;
    });
    textEl.textContent = `Connected to ${labels.join(", ")}`;
    textEl.title = textEl.textContent;
    strip.classList.add("connected");
    if (dot) dot.classList.add("online");
  } else if (activePeerEmail) {
    textEl.textContent = `Target: ${getDisplayName(activePeerEmail)} (not connected)`;
    textEl.title = textEl.textContent;
    strip.classList.remove("connected");
    if (dot) dot.classList.remove("online");
  } else {
    textEl.textContent = "Not connected";
    textEl.title = "Not connected to any peer";
    strip.classList.remove("connected");
    if (dot) dot.classList.remove("online");
  }
}

function syncCipherSelectUI(overrideCipher = null) {
  const sel = $("cipherSelect");
  const note = $("cipherSafetyNote");
  const ind = $("pqcStatusIndicator");
  if (!sel) return;
  sel.disabled = false;
  const rawActive = overrideCipher || (CryptoLayer.getFileCipher ? CryptoLayer.getFileCipher() : "ML-KEM-768+AES-GCM-256");
  const matched = Array.from(sel.options).find(o => o.value === rawActive);
  if (matched) {
    sel.value = matched.value;
  }
  const active = matched ? matched.value : rawActive;
  const tier = CryptoLayer.getCipherTier ? CryptoLayer.getCipherTier(active) : "pq";
  if (note) {
    if (tier === "pq") {
      note.textContent = "quantum safe";
      note.style.color = "#86efac";
    } else if (tier === "safe") {
      note.textContent = "safe • not quantum safe";
      note.style.color = "#facc15";
    } else {
      note.textContent = "not safe • fast";
      note.style.color = "#fca5a5";
    }
  }
  if (ind) {
    ind.classList.remove("tier-green", "tier-yellow", "tier-red", "secured", "rekeying");
    if (tier === "pq") {
      ind.classList.add("tier-green");
      if ($("pqcStatusLabel")) $("pqcStatusLabel").textContent = "pq-safe";
    } else if (tier === "safe") {
      ind.classList.add("tier-yellow");
      if ($("pqcStatusLabel")) $("pqcStatusLabel").textContent = "safe";
    } else {
      ind.classList.add("tier-red");
      if ($("pqcStatusLabel")) $("pqcStatusLabel").textContent = "fast/unsafe";
    }
  }

  syncConnectionStatusStrip();
}

function updatePqcIndicator(peerAuthenticated) {
  const el = $("pqcStatusIndicator");
  const label = $("pqcStatusLabel");
  el.classList.remove("rekeying");
  if (currentUser && peerAuthenticated && CryptoLayer.isReady()) {
    el.classList.add("secured");
    label.textContent = "secured";
  } else {
    el.classList.remove("secured");
    label.textContent = "unsecured";
  }
  syncCipherSelectUI(CryptoLayer.getFileCipher ? CryptoLayer.getFileCipher() : null);
  updateActiveConnectionBanner();
}

$("pqcStatusIndicator").addEventListener("click", () => {
  if (CryptoLayer.isReady()) {
    addSystemMessage(`${CryptoLayer.getSuite()} active. Fingerprint (${getDisplayName(activePeerEmail)}): ${CryptoLayer.getFingerprint()}`);
  } else {
    addSystemMessage("Connection is unsecured. Connect to an authenticated peer first.");
  }
});

// --- Chat Rendering, 3-State Receipts (Sent / Received / Read) & Inline Editing ---
function findMessageWrap(id) {
  if (!id) return null;
  const safeId = typeof CSS !== "undefined" && typeof CSS.escape === "function"
    ? CSS.escape(id)
    : String(id).replace(/"/g, '\\"');
  return document.querySelector(`.msg-wrap[data-msg-id="${safeId}"]`);
}

function addChatMessage({ id, sender, text, isMe, status = "sent" }) {
  const wrap = document.createElement("div");
  wrap.className = `msg-wrap ${isMe ? "me" : "peer"}`;
  wrap.dataset.msgId = id;
  wrap.dataset.rawText = text;
  wrap.dataset.status = isMe && MSG_STATUS_RANK[status] ? status : "";

  const senderEl = document.createElement("div");
  senderEl.className = "msg-sender";
  senderEl.textContent = isMe ? "You" : getDisplayName(sender);

  const bubble = document.createElement("div");
  bubble.className = "msg";
  const textSpan = document.createElement("span");
  textSpan.className = "msg-text";
  textSpan.textContent = text;
  bubble.appendChild(textSpan);

  const footer = document.createElement("div");
  footer.className = "msg-footer";

  const time = document.createElement("span");
  time.className = "msg-time";
  time.textContent = formatDateTime(new Date());
  footer.appendChild(time);

  const editedTag = document.createElement("span");
  editedTag.className = "msg-edited-tag hidden";
  editedTag.textContent = "(edited)";
  footer.appendChild(editedTag);

  if (isMe) {
    const statusEl = document.createElement("span");
    const initStatus = MSG_STATUS_RANK[status] ? status : "sent";
    statusEl.className = `msg-status status-${initStatus}`;
    statusEl.textContent = MSG_STATUS_DISPLAY[initStatus].text;
    statusEl.title = MSG_STATUS_DISPLAY[initStatus].title;
    footer.appendChild(statusEl);
  }

  const actions = document.createElement("span");
  actions.className = "msg-actions";

  const copyBtn = document.createElement("button");
  copyBtn.className = "msg-action-link";
  copyBtn.textContent = "Copy";
  copyBtn.title = "Copy message text to clipboard";
  copyBtn.onclick = async () => {
    const currentText = wrap.dataset.rawText ?? (wrap.querySelector(".msg-text")?.textContent || "");
    try {
      await navigator.clipboard.writeText(currentText);
      showToast("Message copied to clipboard!");
    } catch {
      const ta = document.createElement("textarea");
      ta.value = currentText;
      ta.style.position = "fixed";
      ta.style.opacity = "0";
      document.body.appendChild(ta);
      ta.select();
      try { document.execCommand("copy"); showToast("Message copied to clipboard!"); } catch { showToast("Could not copy message."); }
      document.body.removeChild(ta);
    }
  };
  actions.appendChild(copyBtn);

  if (isMe) {
    const editBtn = document.createElement("button");
    editBtn.className = "msg-action-link";
    editBtn.textContent = "Edit";
    editBtn.title = "Edit message and update both screens";
    editBtn.onclick = () => editMessage(id);

    const recallBtn = document.createElement("button");
    recallBtn.className = "msg-action-link";
    recallBtn.textContent = "Recall";
    recallBtn.title = "Recall message on both screens";
    recallBtn.onclick = () => recallMessage(id);

    actions.append(editBtn, recallBtn);
  }
  footer.appendChild(actions);

  wrap.append(senderEl, bubble, footer);
  $("chatLog").appendChild(wrap);
  $("chatLog").scrollTop = $("chatLog").scrollHeight;
}

function updateMessageStatus(id, nextStatus) {
  if (!MSG_STATUS_RANK[nextStatus]) return;
  const wrap = findMessageWrap(id);
  if (!wrap || !wrap.classList.contains("me") || wrap.dataset.recalled === "1") return;
  const curStatus = wrap.dataset.status || "sent";
  if ((MSG_STATUS_RANK[nextStatus] || 0) <= (MSG_STATUS_RANK[curStatus] || 0)) return;
  wrap.dataset.status = nextStatus;
  const statusEl = wrap.querySelector(".msg-status");
  if (statusEl) {
    statusEl.className = `msg-status status-${nextStatus}`;
    statusEl.textContent = MSG_STATUS_DISPLAY[nextStatus].text;
    statusEl.title = MSG_STATUS_DISPLAY[nextStatus].title;
  }
  recordTranscriptStatus(id, nextStatus);
}

function isMessageElementVisible(wrap) {
  const log = $("chatLog");
  if (!log || !wrap || !wrap.isConnected) return false;
  const logRect = log.getBoundingClientRect();
  if (logRect.height === 0) return false;
  const rect = wrap.getBoundingClientRect();
  return rect.bottom > logRect.top + 4 && rect.top < logRect.bottom - 4;
}

function sendMessageReceipt(status, ids) {
  if (!ids || ids.length === 0) return;
  if (!dataChannel || dataChannel.readyState !== "open" || !CryptoLayer.isReady()) return;
  const payload = JSON.stringify({ kind: "receipt", status, ids });
  CryptoLayer.encryptText(payload, activePeerEmail || null)
    .then((enc) => {
      if (dataChannel && dataChannel.readyState === "open") {
        dataChannel.send(enc);
      }
    })
    .catch(() => {});
}

function flushPendingReadReceipts(forceActive = false) {
  if (pendingUnreadPeerIds.size === 0) return;
  if (document.hidden) return;
  if (!forceActive && !document.hasFocus()) return;
  if (!dataChannel || dataChannel.readyState !== "open" || !CryptoLayer.isReady()) return;

  const readIds = [];
  for (const id of Array.from(pendingUnreadPeerIds)) {
    const wrap = findMessageWrap(id);
    if (!wrap) {
      pendingUnreadPeerIds.delete(id);
      continue;
    }
    if (isMessageElementVisible(wrap)) {
      readIds.push(id);
      pendingUnreadPeerIds.delete(id);
    }
  }
  if (readIds.length > 0) {
    sendMessageReceipt("read", readIds);
  }
}

function flashEditedBubble(bubble) {
  if (!bubble) return;
  bubble.classList.remove("msg-edit-flash");
  void bubble.offsetWidth; // Restart animation on repeat edits
  bubble.classList.add("msg-edit-flash");
}

function restoreBubbleTextView(wrap, text) {
  const bubble = wrap.querySelector(".msg");
  if (!bubble) return;
  bubble.innerHTML = "";
  const textSpan = document.createElement("span");
  textSpan.className = "msg-text";
  textSpan.textContent = text;
  bubble.appendChild(textSpan);
  wrap.dataset.editing = "0";
}

function applyMessageEdit(id, newText, editedAt = null, isLocal = false) {
  const wrap = findMessageWrap(id);
  if (!wrap || wrap.dataset.recalled === "1") return false;
  const cleanText = String(newText ?? "");
  wrap.dataset.rawText = cleanText;
  restoreBubbleTextView(wrap, cleanText);

  const editedTag = wrap.querySelector(".msg-edited-tag");
  if (editedTag) {
    editedTag.classList.remove("hidden");
    const tsLabel = editedAt ? new Date(editedAt).toLocaleTimeString([], { hour: "2-digit", minute: "2-digit" }) : "";
    editedTag.textContent = isLocal ? "(edited • syncing...)" : "(edited)";
    editedTag.title = tsLabel ? `Edited at ${tsLabel}` : "Edited";
  }
  flashEditedBubble(wrap.querySelector(".msg"));
  recordTranscriptEdit(id, cleanText, editedAt);
  return true;
}

function markLocalEditSynced(id, editedAt = null) {
  const wrap = findMessageWrap(id);
  if (!wrap || wrap.dataset.recalled === "1") return;
  const editedTag = wrap.querySelector(".msg-edited-tag");
  if (editedTag) {
    editedTag.classList.remove("hidden");
    editedTag.textContent = "(edited)";
    const tsLabel = editedAt ? new Date(editedAt).toLocaleTimeString([], { hour: "2-digit", minute: "2-digit" }) : "";
    editedTag.title = tsLabel ? `Updated on both screens at ${tsLabel}` : "Updated on both screens";
  }
}

function applyMessageRecall(id) {
  pendingUnreadPeerIds.delete(id);
  const wrap = findMessageWrap(id);
  if (!wrap) return;
  wrap.dataset.recalled = "1";
  wrap.dataset.editing = "0";
  const bubble = wrap.querySelector(".msg");
  if (bubble) {
    bubble.innerHTML = "";
    const textSpan = document.createElement("span");
    textSpan.className = "msg-text";
    textSpan.textContent = "Message recalled";
    bubble.appendChild(textSpan);
    bubble.classList.add("recalled");
  }
  const editedTag = wrap.querySelector(".msg-edited-tag");
  if (editedTag) editedTag.remove();
  const statusEl = wrap.querySelector(".msg-status");
  if (statusEl) statusEl.remove();
  const actions = wrap.querySelector(".msg-actions");
  if (actions) actions.remove();
  recordTranscriptRecall(id);
}

function editMessage(id) {
  const wrap = findMessageWrap(id);
  if (!wrap || wrap.dataset.recalled === "1") return;
  if (!dataChannel || dataChannel.readyState !== "open" || !CryptoLayer.isReady()) {
    showToast("Encrypted connection must be open to edit a sent message.");
    return;
  }
  if (wrap.dataset.editing === "1") {
    const existingInput = wrap.querySelector(".msg-edit-input");
    if (existingInput) existingInput.focus();
    return;
  }

  const bubble = wrap.querySelector(".msg");
  if (!bubble) return;
  const originalText = wrap.dataset.rawText ?? (bubble.querySelector(".msg-text")?.textContent || bubble.textContent);
  wrap.dataset.editing = "1";

  bubble.innerHTML = "";
  const box = document.createElement("div");
  box.className = "msg-edit-box";

  const textarea = document.createElement("textarea");
  textarea.className = "msg-edit-input";
  textarea.value = originalText;

  const controls = document.createElement("div");
  controls.className = "msg-edit-controls";

  const cancelBtn = document.createElement("button");
  cancelBtn.className = "secondary icon-btn";
  cancelBtn.textContent = "Cancel";
  cancelBtn.type = "button";

  const saveBtn = document.createElement("button");
  saveBtn.className = "success icon-btn";
  saveBtn.textContent = "Save";
  saveBtn.type = "button";

  const cancelEdit = () => {
    restoreBubbleTextView(wrap, wrap.dataset.rawText ?? originalText);
    const input = $("msgInput");
    if (input) input.focus();
  };

  const commitEdit = async () => {
    const updated = textarea.value.trim();
    if (!updated) {
      showToast("Message cannot be empty. Use Recall to remove it.");
      textarea.focus();
      return;
    }
    if (updated === originalText) {
      cancelEdit();
      return;
    }
    const openChannels = getOpenPeerChannels();
    if ((!dataChannel || dataChannel.readyState !== "open" || !CryptoLayer.isReady()) && openChannels.length === 0) {
      showToast("Connection lost — edit could not be sent.");
      cancelEdit();
      return;
    }
    saveBtn.disabled = true;
    saveBtn.textContent = "Saving...";
    try {
      const editedAt = new Date().toISOString();
      const payload = JSON.stringify({ kind: "edit", id, text: updated, editedAt });
      const encrypted = await CryptoLayer.encryptText(payload, activePeerEmail || null);
      if (!dataChannel || dataChannel.readyState !== "open") {
        throw new Error("Connection closed before edit was sent.");
      }
      dataChannel.send(encrypted);
      applyMessageEdit(id, updated, editedAt, true);
      const input = $("msgInput");
      if (input) input.focus();
    } catch (err) {
      ErrorLogger.capture("CHAT", "Failed to send message edit", err);
      addSystemMessage("Edit failed: " + err.message);
      cancelEdit();
    }
  };

  cancelBtn.onclick = cancelEdit;
  saveBtn.onclick = commitEdit;
  textarea.addEventListener("keydown", (e) => {
    if (e.key === "Escape") {
      e.preventDefault();
      cancelEdit();
    } else if (e.key === "Enter" && !e.shiftKey) {
      e.preventDefault();
      commitEdit();
    }
  });

  controls.append(cancelBtn, saveBtn);
  box.append(textarea, controls);
  bubble.appendChild(box);
  textarea.focus();
  textarea.setSelectionRange(textarea.value.length, textarea.value.length);
}

async function recallMessage(id) {
  if (!dataChannel || dataChannel.readyState !== "open" || !CryptoLayer.isReady()) {
    showToast("Encrypted connection must be open to recall a message.");
    return;
  }
  try {
    const payload = JSON.stringify({ kind: "recall", id });
    dataChannel.send(await CryptoLayer.encryptText(payload, activePeerEmail || null));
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
    if (f.name) {
      rowEls.set(f.name, { row, nameEl, metaEl, szEl });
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

  const statsEl = document.createElement("div");
  statsEl.className = "file-stats-box hidden";
  statsEl.innerHTML =
    '<div>Speed: <b class="stat-speed">—</b></div>' +
    '<div>ETA: <b class="stat-eta">—</b></div>' +
    '<div class="stat-wide">Transferred: <b class="stat-transferred">0 B</b></div>' +
    '<div class="stat-wide">Cipher: <b class="stat-cipher">—</b></div>' +
    '<div class="stat-wide">Route: <b class="stat-route">—</b></div>';

  const tsFooter = document.createElement("div");
  tsFooter.className = "msg-footer";
  const tsSpan = document.createElement("span");
  tsSpan.className = "msg-time";
  tsSpan.textContent = formatDateTime(new Date());
  tsFooter.appendChild(tsSpan);

  card.append(title, list, track, statsEl, statusEl, actionsEl);
  wrap.append(senderEl, card, tsFooter);
  $("chatLog").appendChild(wrap);
  $("chatLog").scrollTop = $("chatLog").scrollHeight;

  return { wrap, track, fill, statsEl, statusEl, actionsEl, rowEls };
}


// --- File Transfer v2.7.27: Live Stats, Route Detection, Pause/Stop/Terminate, Approval-Gated Resume & Cipher Negotiation ---
const interruptedTransfers = new Map(); // batchId -> { batchId, direction, peerEmail, fileNames, totalSize, bytesDone, nextChunkByFile, savedAt }

function formatTransferEta(remainingBytes, bytesPerSec) {
  if (!bytesPerSec || bytesPerSec <= 0 || remainingBytes <= 0) return remainingBytes <= 0 ? "0s" : "—";
  const sec = Math.max(1, Math.round(remainingBytes / bytesPerSec));
  if (sec < 60) return `${sec}s`;
  const m = Math.floor(sec / 60);
  const s = sec % 60;
  return `${m}m ${s}s`;
}

async function detectConnectionRoute(targetPc = pc) {
  const sigHost = (() => {
    try { return new URL($("serverUrl")?.value || DEFAULT_SIGNALING_URL).host; }
    catch { return "Signaling Server"; }
  })();
  if (!targetPc || typeof targetPc.getStats !== "function") {
    return `Via server (${sigHost})`;
  }
  try {
    const stats = await targetPc.getStats();
    let nominatedPair = null;
    let succeededPair = null;
    let activeTransportPairId = null;
    const candidates = new Map();
    const pairs = new Map();
    stats.forEach((report) => {
      if (report.type === "transport" && report.selectedCandidatePairId) {
        activeTransportPairId = report.selectedCandidatePairId;
      }
      if (report.type === "local-candidate" || report.type === "remote-candidate") {
        candidates.set(report.id, report);
      }
      if (report.type === "candidate-pair") {
        pairs.set(report.id, report);
        if (report.state === "succeeded" && report.nominated) nominatedPair = report;
        if (report.state === "succeeded" && !succeededPair) succeededPair = report;
      }
    });
    const selectedPair = (activeTransportPairId && pairs.get(activeTransportPairId)) || nominatedPair || succeededPair;
    if (selectedPair) {
      const localC = candidates.get(selectedPair.localCandidateId);
      const remoteC = candidates.get(selectedPair.remoteCandidateId);
      const isRelay = localC?.candidateType === "relay" || remoteC?.candidateType === "relay";
      if (isRelay) {
        const relayUrl = localC?.url || remoteC?.url || sigHost;
        return `Via TURN relay (${relayUrl})`;
      }
      return `Direct P2P (${localC?.candidateType || "host"} ↔ ${remoteC?.candidateType || "host"})`;
    }
  } catch {}
  return `Direct P2P (signaled via ${sigHost})`;
}

function updateFileCardStats(ui, { speedLabel, bytesPerSec, remainingBytes, transferredBytes, totalBytes, cipher, route }) {
  if (!ui?.statsEl) return;
  ui.statsEl.classList.remove("hidden");
  const spEl = ui.statsEl.querySelector(".stat-speed");
  const etaEl = ui.statsEl.querySelector(".stat-eta");
  const trEl = ui.statsEl.querySelector(".stat-transferred");
  const ciEl = ui.statsEl.querySelector(".stat-cipher");
  const rtEl = ui.statsEl.querySelector(".stat-route");
  if (spEl) spEl.textContent = `${speedLabel} ${formatBytes(bytesPerSec || 0)}/s`;
  if (etaEl) etaEl.textContent = formatTransferEta(remainingBytes, bytesPerSec);
  if (trEl && typeof transferredBytes === "number") {
    trEl.textContent = typeof totalBytes === "number" && totalBytes > 0
      ? `${formatBytes(transferredBytes)} / ${formatBytes(totalBytes)}`
      : formatBytes(transferredBytes);
  }
  if (ciEl && cipher) {
    const pqSafe = Boolean(CryptoLayer.isQuantumSafeCipher && CryptoLayer.isQuantumSafeCipher(cipher));
    ciEl.textContent = pqSafe ? `${cipher} (quantum safe)` : `${cipher} (not quantum safe)`;
  }
  if (rtEl && route) rtEl.textContent = route;
}

async function persistInterruptedTransferState(record) {
  interruptedTransfers.set(record.batchId, record);
  const arr = Array.from(interruptedTransfers.values()).slice(-20);
  await Vault.setLocal("interruptedTransfers", arr).catch(() => {});
}

async function clearInterruptedTransferState(batchId) {
  interruptedTransfers.delete(batchId);
  const arr = Array.from(interruptedTransfers.values());
  await Vault.setLocal("interruptedTransfers", arr).catch(() => {});
}

let pendingCipherNegotiation = null;

async function negotiateOptimalFileCipher() {
  if (!dataChannel || dataChannel.readyState !== "open" || !CryptoLayer.isReady()) return;
  if (pendingCipherNegotiation) {
    try { await pendingCipherNegotiation; } catch {}
    return;
  }
  pendingCipherNegotiation = (async () => {
    try {
      const myScores = await CryptoLayer.benchmarkFileCiphers();
      await new Promise((resolve) => {
        const timer = setTimeout(resolve, 600);
        const onAck = (cipher) => {
          clearTimeout(timer);
          resolve(cipher);
        };
        window.__scCipherAckResolver = onAck;
        sendEncryptedControl({ kind: "file-cipher-offer", scores: myScores }).catch(() => {
          clearTimeout(timer);
          resolve();
        });
      });
    } catch {}
    finally {
      window.__scCipherAckResolver = null;
      pendingCipherNegotiation = null;
    }
  })();
  await pendingCipherNegotiation;
}

function setPauseButtonState(ui, isPaused) {
  if (!ui?.actionsEl) return;
  const btn = ui.actionsEl.querySelector(".file-pause-btn");
  if (btn) btn.textContent = isPaused ? "Resume" : "Pause";
}

function getConferenceRecipients(batchId = null) {
  const meLower = (currentUser?.email || "").trim().toLowerCase();
  const recipients = new Set();
  const grp = getSelectedGroup();
  if (grp && Array.isArray(grp.members)) {
    grp.members.forEach(m => {
      const em = String(m || "").trim().toLowerCase();
      if (em && em !== meLower) recipients.add(em);
    });
  }
  activeGroupCallParticipants.forEach(m => {
    const em = String(m || "").trim().toLowerCase();
    if (em && em !== meLower) recipients.add(em);
  });
  for (const [em] of peerSessions.entries()) {
    const clean = String(em || "").trim().toLowerCase();
    if (clean && clean !== meLower) recipients.add(clean);
  }
  if (batchId) {
    const approval = pendingGroupFileApprovals.get(batchId);
    if (approval && approval.members) {
      approval.members.forEach(m => {
        const em = String(m || "").trim().toLowerCase();
        if (em && em !== meLower) recipients.add(em);
      });
    }
  }
  if (activePeerEmail) {
    const p = String(activePeerEmail).trim().toLowerCase();
    if (p && p !== meLower) recipients.add(p);
  }
  return Array.from(recipients);
}

async function broadcastFileControlToConference(batchId, controlObj) {
  const recipients = getConferenceRecipients(batchId);
  const enc = CryptoLayer.isReady() ? await CryptoLayer.encryptText(JSON.stringify(controlObj)).catch(() => null) : null;
  let sentCount = 0;

  for (const em of recipients) {
    const sess = peerSessions.get(em);
    if (enc && sess && sess.dc && sess.dc.readyState === "open") {
      try { sess.dc.send(enc); sentCount++; } catch {}
    }
    sendSignal({
      type: "group-file-control",
      to: em,
      from: currentUser?.email,
      batchId,
      control: controlObj
    });
  }

  if (enc && dataChannel && dataChannel.readyState === "open") {
    try { dataChannel.send(enc); sentCount++; } catch {}
  } else if (sentCount === 0) {
    await sendEncryptedControl(controlObj);
  }
}

async function forceCancelOutgoingBatch(batchId) {
  const b = outgoingBatches.get(batchId);
  if (b) {
    b.cancelled = true;
    b.paused = false;
    if (b.saveAckTimer) clearTimeout(b.saveAckTimer);
    if (b.ui) {
      b.ui.actionsEl.innerHTML = "";
      b.ui.statusEl.textContent = "Cancelled by sender";
      updateFileCardStats(b.ui, {
        speedLabel: "↑",
        bytesPerSec: 0,
        remainingBytes: 0,
        cipher: CryptoLayer.getFileCipher(),
        route: b.routeLabel
      });
    }
  }
  await broadcastFileControlToConference(batchId, { kind: "file-cancel", batchId, by: "sender", from: currentUser?.email }).catch(() => {});
  await clearInterruptedTransferState(batchId);
  outgoingBatches.delete(batchId);
  addSystemMessage(`Cancelled outgoing file transfer (${batchId.slice(0, 8)}) for all conference participants.`);
}

function attachSenderTransferControls(batchId, ui) {
  ui.actionsEl.innerHTML = "";
  const pauseBtn = document.createElement("button");
  pauseBtn.className = "secondary icon-btn file-pause-btn";
  pauseBtn.textContent = "Pause";
  pauseBtn.onclick = async () => {
    const b = outgoingBatches.get(batchId);
    if (!b) return;
    if (!b.paused) {
      b.paused = true;
      b.lastSampleBytes = b.sentBytes || 0;
      b.lastSampleTs = Date.now();
      setPauseButtonState(ui, true);
      updateFileCardStats(ui, { speedLabel: "↑", bytesPerSec: 0, remainingBytes: Math.max(0, b.totalSize - (b.sentBytes || 0)), cipher: CryptoLayer.getFileCipher(), route: b.routeLabel });
      const pNames = Array.from(b.files.values()).map(f => f.name).join(", ");
      addSystemMessage(`Transfer of file "${pNames}" paused at ${formatDateTime(new Date())}.`);
      ui.statusEl.textContent = "Paused — click Resume (peer approval required) to continue";
      await sendEncryptedControl({ kind: "file-pause", batchId }).catch(() => {});
    } else {
      ui.statusEl.textContent = "Requesting peer approval to resume upload...";
      await sendEncryptedControl({ kind: "file-resume-request", batchId, from: currentUser?.email, direction: "upload" }).catch(() => {});
    }
  };
  const termBtn = document.createElement("button");
  termBtn.className = "danger icon-btn";
  termBtn.textContent = "Terminate";
  termBtn.onclick = async () => {
    const b = outgoingBatches.get(batchId);
    if (b) { b.cancelled = true; b.paused = false; }
    ui.actionsEl.innerHTML = "";
    ui.statusEl.textContent = "Terminated by sender";
    updateFileCardStats(ui, { speedLabel: "↑", bytesPerSec: 0, remainingBytes: 0, cipher: CryptoLayer.getFileCipher(), route: b?.routeLabel });
    await broadcastFileControlToConference(batchId, { kind: "file-cancel", batchId, by: "sender", from: currentUser?.email }).catch(() => {});
    await clearInterruptedTransferState(batchId);
    outgoingBatches.delete(batchId);
    addSystemMessage(`Terminated file transfer (${batchId.slice(0, 8)}) for all conference participants.`);
  };
  const cancelBtn = document.createElement("button");
  cancelBtn.className = "danger icon-btn";
  cancelBtn.textContent = "Cancel";
  cancelBtn.title = "Cancel transfer immediately (even if stuck) and prompt receiver to delete";
  cancelBtn.onclick = async () => {
    cancelBtn.disabled = true;
    await forceCancelOutgoingBatch(batchId);
  };
  ui.actionsEl.append(pauseBtn, cancelBtn, termBtn);
}

function attachReceiverTransferControls(batchId, ui) {
  ui.actionsEl.innerHTML = "";
  const pauseBtn = document.createElement("button");
  pauseBtn.className = "secondary icon-btn file-pause-btn";
  pauseBtn.textContent = "Pause";
  pauseBtn.onclick = async () => {
    const b = incomingBatches.get(batchId);
    if (!b) return;
    if (!b.paused) {
      b.paused = true;
      b.lastSampleBytes = b.totalReceived || 0;
      b.lastSampleTs = Date.now();
      setPauseButtonState(ui, true);
      updateFileCardStats(ui, { speedLabel: "↓", bytesPerSec: 0, remainingBytes: Math.max(0, b.totalSize - (b.totalReceived || 0)), cipher: b.activeCipher || CryptoLayer.getFileCipher(), route: b.routeLabel });
      const pNames = Array.from(b.files.values()).map(f => f.name).join(", ");
      addSystemMessage(`Transfer of file "${pNames}" paused at ${formatDateTime(new Date())}.`);
      ui.statusEl.textContent = "Paused — click Resume (sender approval required) to continue";
      await sendEncryptedControl({ kind: "file-pause", batchId }).catch(() => {});
    } else {
      ui.statusEl.textContent = "Requesting sender approval to resume download...";
      await sendEncryptedControl({ kind: "file-resume-request", batchId, from: currentUser?.email, direction: "download" }).catch(() => {});
    }
  };
  const stopBtn = document.createElement("button");
  stopBtn.className = "danger icon-btn";
  stopBtn.textContent = "Stop";
  stopBtn.onclick = async () => {
    const b = incomingBatches.get(batchId);
    if (b) {
      for (const [, st] of b.files.entries()) {
        if (st.writable) { try { await st.writable.abort(); } catch {} }
        st.chunks = [];
      }
      incomingBatches.delete(batchId);
    }
    ui.actionsEl.innerHTML = "";
    ui.statusEl.textContent = "Stopped / terminated by receiver";
    updateFileCardStats(ui, { speedLabel: "↓", bytesPerSec: 0, remainingBytes: 0, cipher: b?.activeCipher || CryptoLayer.getFileCipher(), route: b?.routeLabel });
    await sendEncryptedControl({ kind: "file-cancel", batchId }).catch(() => {});
    await clearInterruptedTransferState(batchId);
  };
  const rxCancelBtn = document.createElement("button");
  rxCancelBtn.className = "danger icon-btn";
  rxCancelBtn.textContent = "Cancel";
  rxCancelBtn.title = "Cancel transfer now and notify sender";
  rxCancelBtn.onclick = async () => {
    rxCancelBtn.disabled = true;
    const b = incomingBatches.get(batchId);
    if (b) {
      b.paused = false;
      for (const [, st] of b.files.entries()) {
        st.failedError = "Cancelled by receiver";
        if (st.writable) { try { await st.writable.abort(); } catch {} st.writable = null; }
        st.chunks = [];
      }
      incomingBatches.delete(batchId);
    }
    ui.actionsEl.innerHTML = "";
    ui.statusEl.textContent = "Cancelled by receiver";
    updateFileCardStats(ui, {
      speedLabel: "↓",
      bytesPerSec: 0,
      remainingBytes: 0,
      cipher: b?.activeCipher || CryptoLayer.getFileCipher(),
      route: b?.routeLabel
    });
    await sendEncryptedControl({ kind: "file-cancel", batchId, by: "receiver" }).catch(() => {});
    await clearInterruptedTransferState(batchId);
    addSystemMessage(`Cancelled incoming file transfer (${batchId.slice(0, 8)}) — notified sender.`);
  };
  ui.actionsEl.append(pauseBtn, rxCancelBtn, stopBtn);
}

async function sendEncryptedControl(obj) {
  if (!dataChannel || dataChannel.readyState !== "open" || !CryptoLayer.isReady()) {
    throw new Error("Encrypted channel is not open.");
  }
  const targetPeer = obj?.to || activePeerEmail || null;
  const encrypted = await CryptoLayer.encryptText(JSON.stringify(obj), targetPeer);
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

async function runBackgroundCipherProbe(epoch) {
  if (bgBenchmarkDoneEpoch === epoch) return;
  bgBenchmarkDoneEpoch = epoch;
  try {
    await CryptoLayer.setFileCipher("ML-KEM-1024+AES-GCM-256");
    syncCipherSelectUI("ML-KEM-1024+AES-GCM-256");
    addSystemMessage("Cipher policy: locked to most secure ML-KEM-1024+AES-GCM-256 (probe downgrade disabled).");
  } catch (err) {
    ErrorLogger.warn("CRYPTO", "Cipher lock enforcement failed", err);
  }
}

function showFastestCipherPrompt(fastestCipher, speedMbps, rttMs) {
  const modal = $("fastestCipherModal");
  const textEl = $("fastestCipherText");
  if (!modal || !textEl) return;
  const speedText = speedMbps > 0 ? ` (~${speedMbps.toFixed(1)} MB/s)` : "";
  const rttText = typeof rttMs === "number" && rttMs >= 0 ? `, RTT ~${rttMs} ms` : "";
  textEl.textContent = `Fastest cipher between peers is ${fastestCipher}${speedText}${rttText}. Set it as the default for this call?`;
  modal.classList.remove("hidden");

  $("acceptFastestCipherBtn").onclick = async () => {
    modal.classList.add("hidden");
    await CryptoLayer.setFileCipher(fastestCipher);
    syncCipherSelectUI(fastestCipher);
    await sendEncryptedControl({ kind: "file-cipher-switch", cipher: fastestCipher }).catch(() => {});
    addSystemMessage(`Default call cipher set to fastest: ${fastestCipher}.`);
    showToast(`Default cipher set to ${fastestCipher}`);
  };
  $("declineFastestCipherBtn").onclick = async () => {
    modal.classList.add("hidden");
    const kept = CryptoLayer.getFileCipher ? CryptoLayer.getFileCipher() : "ML-KEM-1024+AES-GCM-256";
    await syncCipherAcrossGroupAndPeers(kept, "keep-current");
    addSystemMessage(`Keeping current cipher (${kept}) — synchronized to all peers.`);
  };
}

function openFileTierPicker(fileList) {
  pendingFileSendList = Array.from(fileList || []);
  if (pendingFileSendList.length === 0) return;
  const modal = $("fileTierModal");
  if (!modal) {
    performSelectedFilesSend(pendingFileSendList, "secure");
    return;
  }
  const sub = $("fileTierSubtitle");
  if (sub) {
    const names = pendingFileSendList.map(f => f.name).join(", ");
    sub.textContent = `Select encryption profile for ${pendingFileSendList.length} file(s): ${names}`;
  }
  modal.classList.remove("hidden");

  const choose = async (tier) => {
    modal.classList.add("hidden");
    const filesToSend = pendingFileSendList;
    pendingFileSendList = null;
    if (!filesToSend || filesToSend.length === 0) return;
    await performSelectedFilesSend(filesToSend, tier);
  };

  $("tierUltraBtn").onclick = () => choose("ultra");
  $("tierSecureBtn").onclick = () => choose("secure");
  $("tierFastBtn").onclick = () => choose("fast");
  $("cancelFileTierBtn").onclick = () => {
    modal.classList.add("hidden");
    pendingFileSendList = null;
  };
}

async function handleSelectedFilesToSend(fileList) {
  if (!fileList || fileList.length === 0) return;
  if (!dataChannel || dataChannel.readyState !== "open" || !CryptoLayer.isReady()) {
    showToast("Connect to a peer first before sending files.");
    return;
  }
  const activeCipher = getActiveSelectedCipher();
  await CryptoLayer.setFileCipher(activeCipher);
  syncCipherSelectUI(activeCipher);
  await performSelectedFilesSend(fileList, activeCipher);
}

async function syncToOriginatorCipher(cipherValue, sourceLabel = "originator") {
  const target = normalizeSessionCipherValue(cipherValue);
  originatorCipher = target;
  cipherHandshakeDone = false;
  const activeCipher = await CryptoLayer.setFileCipher(target);
  const sel = $("cipherSelect");
  if (sel) sel.value = activeCipher;
  syncCipherSelectUI(activeCipher);
  addSystemMessage(`Synchronized to ${sourceLabel} cipher: ${activeCipher}`);
  return activeCipher;
}

function normalizeSessionCipherValue(val) {
  if (val === "ML-KEM-768+AES-GCM-256" || val === "AES-GCM-256" || val === "ML-KEM-1024+AES-GCM-256") {
    return val;
  }
  return "ML-KEM-1024+AES-GCM-256";
}

function getActiveSelectedCipher() {
  const sel = $("cipherSelect");
  const val = sel && sel.value ? sel.value : (CryptoLayer.getFileCipher ? CryptoLayer.getFileCipher() : "ML-KEM-1024+AES-GCM-256");
  if (val === "ML-KEM-768+AES-GCM-256" || val === "AES-GCM-256" || val === "ML-KEM-1024+AES-GCM-256") {
    return val;
  }
  return "ML-KEM-1024+AES-GCM-256";
}

async function performSelectedFilesSend(fileList, cipherOverride = null) {
  if (!fileList || fileList.length === 0) return;
  if (!dataChannel || dataChannel.readyState !== "open" || !CryptoLayer.isReady()) {
    showToast("Connect to a peer first before sending files.");
    return;
  }

  const filesArr = Array.from(fileList);
  const chosenCipher = cipherOverride || getActiveSelectedCipher();
  await CryptoLayer.setFileCipher(chosenCipher);
  syncCipherSelectUI(chosenCipher);
  sendEncryptedControl({ kind: "file-cipher-switch", cipher: chosenCipher }).catch(() => {});
  addSystemMessage(`Using active cipher for transfer: ${chosenCipher}.`);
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

  // Step 1: Compress & HMAC-sign before notifying peer
  let activeFilesMap = filesMap;
  let activeOfferFiles = offerFiles;
  let activeTotalSize = totalSize;
  let isArchived = false;
  let pkgSha256 = null;

  try {
    const secretBytes = CryptoLayer.getRawSecret ? CryptoLayer.getRawSecret() : null;
    const res = await packAndSignFiles(
      offerFiles.map(f => ({ ...f, file: filesMap.get(f.fileId).file })),
      secretBytes
    );
    if (res.packed) {
      const pkgFileId = `pkg-${batchId}`;
      const pkgName = `secure-comm-${batchId.slice(0, 8)}.scpak`;
      const pkgFile = new File([res.archiveBytes], pkgName, { type: "application/octet-stream" });
      pkgSha256 = await computeSha256Hex(res.archiveBytes);
      activeFilesMap = new Map([[pkgFileId, { file: pkgFile, name: pkgName, size: pkgFile.size, type: "application/octet-stream", sha256: pkgSha256 }]]);
      activeOfferFiles = [{ fileId: pkgFileId, name: pkgName, size: pkgFile.size, type: "application/octet-stream", sha256: pkgSha256 }];
      activeTotalSize = pkgFile.size;
      isArchived = true;
      addSystemMessage(`Step 1/3: Compressed & HMAC-signed ${offerFiles.length} file(s) (${formatBytes(totalSize)} -> ${formatBytes(pkgFile.size)}).`);
    }
  } catch (packErr) {
    ErrorLogger.warn("FILE", "Archive pack/sign skipped; falling back to raw chunked files", packErr);
  }

  const ui = createFileCard({ batchId, sender: currentUser.email, files: isArchived ? offerFiles : activeOfferFiles, isMe: true, totalSize: isArchived ? totalSize : activeTotalSize });
  const cancelBtn = document.createElement("button");
  cancelBtn.className = "danger icon-btn";
  cancelBtn.textContent = "Cancel";
  cancelBtn.onclick = async () => {
    const b = outgoingBatches.get(batchId);
    if (b) b.cancelled = true;
    ui.actionsEl.innerHTML = "";
    ui.statusEl.textContent = "Cancelled";
    try { await broadcastFileControlToConference(batchId, { kind: "file-cancel", batchId, by: "sender", from: currentUser?.email }); } catch {}
    outgoingBatches.delete(batchId);
  };
  ui.actionsEl.appendChild(cancelBtn);

  outgoingBatches.set(batchId, {
    files: activeFilesMap,
    offerFiles: activeOfferFiles,
    originalFiles: isArchived ? offerFiles : null,
    archived: isArchived,
    totalSize: activeTotalSize,
    cancelled: false,
    ui
  });

  try {
    // Step 2: Notify peer of pending compressed file & wait for approval
    ui.statusEl.textContent = isArchived
      ? "Compressed & signed — waiting for peer approval..."
      : "Waiting for peer to accept...";
    const senderAttest = await CryptoLayer.createCipherAttestation(batchId, chosenCipher);
    const outBatch = outgoingBatches.get(batchId);
    if (outBatch) {
      outBatch.cipher = chosenCipher;
      outBatch.cipherVerified = false;
      outBatch.attestation = senderAttest;
    }
    const activeGrpForFiles = getSelectedGroup();
    const grpMemberTargets = activeGrpForFiles && Array.isArray(activeGrpForFiles.members)
      ? Array.from(new Set(
          activeGrpForFiles.members
            .map(m => String(m || "").trim().toLowerCase())
            .filter(m => m && m !== currentUser.email.toLowerCase())
        ))
      : [];

    if (grpMemberTargets.length > 0) {
      addSystemMessage(`Pinging ${grpMemberTargets.length} group member(s) before file transfer...`);
      const pingRes = await Promise.all(grpMemberTargets.map(async (em) => ({ em, pres: await checkPeerPresence(em) })));
      const reachable = pingRes.filter(r => r.pres.online).map(r => r.em);
      const unreachable = pingRes.filter(r => !r.pres.online).map(r => r.em);
      if (unreachable.length > 0) {
        addSystemMessage(`File transfer skip (offline): ${unreachable.map(getDisplayName).join(", ")}.`);
      }
      if (reachable.length === 0) {
        ui.statusEl.textContent = "No group members reachable for file transfer";
        outgoingBatches.delete(batchId);
        return;
      }
      addSystemMessage(`Awaiting file acceptance from: ${reachable.map(getDisplayName).join(", ")}...`);
      const approvalPromise = new Promise((resolve) => {
        const timer = setTimeout(() => {
          const rec = pendingGroupFileApprovals.get(batchId);
          pendingGroupFileApprovals.delete(batchId);
          resolve(Array.from(rec?.accepted || []));
        }, 25000);
        pendingGroupFileApprovals.set(batchId, {
          members: new Set(reachable),
          accepted: new Set(),
          declined: new Set(),
          timer,
          resolve
        });
      });

      const offerPayload = {
        kind: "file-offer",
        batchId,
        sender: currentUser.email,
        groupId: activeGrpForFiles.id,
        groupName: activeGrpForFiles.name,
        cipher: chosenCipher,
        cipherAttest: senderAttest,
        files: activeOfferFiles,
        originalFiles: isArchived ? offerFiles : undefined,
        archived: isArchived,
        totalSize: activeTotalSize
      };
      const encOffer = await CryptoLayer.encryptText(JSON.stringify(offerPayload));
      const allTargets = Array.from(new Set([...reachable, ...getConferenceRecipients(batchId)]));
      for (const mEmail of allTargets) {
        const sess = peerSessions.get(mEmail);
        if (sess && sess.dc && sess.dc.readyState === "open") {
          try { sess.dc.send(encOffer); } catch {}
        }
        sendSignal({ type: "group-file-offer", to: mEmail, from: currentUser.email, offer: offerPayload });
      }
      if (dataChannel && dataChannel.readyState === "open") {
        try { dataChannel.send(encOffer); } catch {}
      }
      const acceptedPeers = await approvalPromise;
      const missingPeers = reachable.filter(em => !acceptedPeers.includes(em));
      if (missingPeers.length > 0) {
        ui.statusEl.textContent = `Blocked: waiting for acceptance from ${missingPeers.map(getDisplayName).join(", ")}`;
        addSystemMessage(`File transfer held — not all members accepted yet: ${missingPeers.map(getDisplayName).join(", ")}.`);
        outgoingBatches.delete(batchId);
        return;
      }
      addSystemMessage(`All ${acceptedPeers.length} group member(s) accepted — starting transfer.`);
    } else {
      await sendEncryptedControl({
        kind: "file-offer",
        batchId,
        sender: currentUser.email,
        cipher: chosenCipher,
        cipherAttest: senderAttest,
        files: activeOfferFiles,
        originalFiles: isArchived ? offerFiles : undefined,
        archived: isArchived,
        totalSize: activeTotalSize
      });
    }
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

  if (!String(CryptoLayer.getFileCipher() || "").startsWith("ML-KEM")) { await negotiateOptimalFileCipher(); }
  const transferRoute = await detectConnectionRoute(localPc);
  const transferCipher = CryptoLayer.getFileCipher();
  const transferStartTs = Date.now();
  attachSenderTransferControls(batchId, ui);
  const fileNamesSummary = Array.from(files.values()).map(f => `${f.name} (${formatBytes(f.size)})`).join(", ");
  addSystemMessage(`Sending ${files.size} file(s): ${fileNamesSummary} | Cipher: ${transferCipher} | Route: ${transferRoute}`);
  recordTranscriptFile({
    direction: "sending",
    summary: `${fileNamesSummary} | Cipher: ${transferCipher} | Route: ${transferRoute}`
  });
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

        while (batch.paused && !batch.cancelled) {
          await new Promise(r => setTimeout(r, 200));
        }
        if (batch.cancelled) break;
        const encryptedFrame = await CryptoLayer.encryptFileChunk(plainEnv, "SC-FILE-CHUNK-V1");
        if (dataChannel !== localDc || localDc.readyState !== "open") {
          throw new Error("DataChannel closed before encrypted chunk could be sent.");
        }
        // Send an exact standalone ArrayBuffer slice to avoid any TypedArray view-offset issues
        const exactBuf = encryptedFrame.buffer.slice(
          encryptedFrame.byteOffset,
          encryptedFrame.byteOffset + encryptedFrame.byteLength
        );
        localDc.send(exactBuf);
        for (const [peerEm, sess] of peerSessions.entries()) {
          if (sess && sess.dc && sess.dc !== localDc && sess.dc.readyState === "open") {
            try { sess.dc.send(exactBuf); } catch {}
          }
        }
        lastPeerActivityTs = Date.now();

        sentBytes += chunkBytes.length;
        batch.lastChunkIndex = index;
        batch.lastSentBytes = sentBytes;
        const pct = totalSize > 0 ? Math.min(100, Math.round((sentBytes / totalSize) * 100)) : 100;
        ui.fill.style.width = `${pct}%`;
        batch.sentBytes = sentBytes;
        batch.routeLabel = transferRoute;
        if (!batch.lastSampleTs) { batch.lastSampleTs = transferStartTs; batch.lastSampleBytes = 0; batch.lastStatsUiTs = 0; }
        const nowTs = Date.now();
        if (nowTs - batch.lastSampleTs >= 1000 || sentBytes >= totalSize || batch.lastStatsUiTs === 0) {
          const winSec = Math.max(0.2, (nowTs - batch.lastSampleTs) / 1000);
          const upBps = batch.paused ? 0 : Math.max(0, (sentBytes - batch.lastSampleBytes) / winSec);
          batch.lastSampleTs = nowTs;
          batch.lastSampleBytes = sentBytes;
          batch.lastStatsUiTs = nowTs;
          updateFileCardStats(ui, {
            speedLabel: "↑",
            bytesPerSec: upBps,
            remainingBytes: Math.max(0, totalSize - sentBytes),
            transferredBytes: sentBytes,
            totalBytes: totalSize,
            cipher: transferCipher,
            route: transferRoute
          });
        }
        ui.statusEl.textContent = `Sending encrypted: ${name} (${pct}%)`;
      }

      if (!batch.cancelled) {
        ui.statusEl.textContent = `Flushing encrypted buffer to peer (${name})...`;
        while (localDc && localDc.readyState === "open" && localDc.bufferedAmount > 0 && !batch.cancelled) {
          await new Promise(r => setTimeout(r, 80));
        }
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
      ui.statusEl.textContent = "Sent to peer — awaiting receiver save confirmation...";
      updateFileCardStats(ui, { speedLabel: "↑", bytesPerSec: 0, remainingBytes: 0, cipher: transferCipher, route: transferRoute });
      addSystemMessage(`Sent ${files.size} file(s): ${fileNamesSummary} | Cipher: ${transferCipher} | Route: ${transferRoute}`);
      recordTranscriptFile({
        direction: "sent",
        summary: `${fileNamesSummary} | Cipher: ${transferCipher} | Route: ${transferRoute}`
      });
      batch.saveAckTimer = setTimeout(() => {
        if (outgoingBatches.has(batchId)) {
          ui.statusEl.textContent = "Delivered to peer (save confirmation pending on receiver)";
          outgoingBatches.delete(batchId);
        }
      }, 25000);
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
  const displayName = st.saveName || st.name;
  const rowInfo = batch.ui.rowEls?.get(st.fileId) || batch.ui.rowEls?.get(displayName) || (batch.ui.rowEls ? Array.from(batch.ui.rowEls.values())[0] : null);
  if (!rowInfo) return;
  const { row, nameEl, metaEl } = rowInfo;

  row.classList.remove("saved-fs");
  row.classList.add("saved-openable");
  row.title = `Saved — click Open or double-click "${displayName}"`;

  if (!metaEl.querySelector(".file-open-hint")) {
    const hint = document.createElement("button");
    hint.type = "button";
    hint.className = "file-open-hint";
    hint.textContent = "Open";
    hint.title = `Open "${displayName}" with default app`;
    hint.onclick = (e) => {
      e.stopPropagation();
      openSavedFileWithSystemApp(downloadId, displayName);
    };
    metaEl.appendChild(hint);
  }

  if (!metaEl.querySelector(".file-folder-btn") && chrome.downloads && typeof chrome.downloads.show === "function") {
    const folderBtn = document.createElement("button");
    folderBtn.type = "button";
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

  nameEl.title = `Click Open or double-click "${displayName}"`;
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
    let fallbackTried = false;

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
        const errCode = delta.error?.current || null;
        ErrorLogger.logAction("DOWNLOAD_DELTA", String(dlId), { state: delta.state?.current, error: errCode });
        if (errCode === "USER_CANCELED" && !fallbackTried) {
          fallbackTried = true;
          ErrorLogger.logAction("DOWNLOAD_FALLBACK", filename, { reason: "USER_CANCELED", saveAs: false });
          chrome.downloads.download({ url, filename, saveAs: false }, (fid) => {
            if (chrome.runtime.lastError || typeof fid !== "number") {
              finishErr("Save cancelled.");
              return;
            }
            dlId = fid;
          });
          return;
        }
        const reason = errCode || "Save cancelled or interrupted";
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
      ErrorLogger.logAction("DOWNLOAD_START", filename, { bytes: blob.size, saveAs: true });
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
  if (batch.ui.actionsEl) batch.ui.actionsEl.innerHTML = "";
  updateFileCardStats(batch.ui, {
    speedLabel: "↓",
    bytesPerSec: 0,
    remainingBytes: 0,
    cipher: batch.activeCipher || CryptoLayer.getFileCipher(),
    route: batch.routeLabel
  });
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
  ErrorLogger.logAction("FILE_OFFER_IN", msg?.batchId || "unknown", { from: msg?.sender, count: msg?.files?.length || 0, totalSize: msg?.totalSize || 0, cipher: msg?.cipher || null });
  const { batchId, sender, files, totalSize } = msg;
  if (!batchId || !Array.isArray(files) || files.length === 0) return;

  const safeFiles = files.map(f => ({
    fileId: f.fileId,
    name: sanitizeFileName(f.name),
    size: Number(f.size) || 0,
    type: f.type || "application/octet-stream",
    sha256: f.sha256 || null
  }));

  const displayFiles = (msg.archived && Array.isArray(msg.originalFiles) && msg.originalFiles.length > 0)
    ? msg.originalFiles.map(f => ({ fileId: f.fileId, name: sanitizeFileName(f.name), size: Number(f.size) || 0, type: f.type || "application/octet-stream" }))
    : safeFiles;
  const ui = createFileCard({ batchId, sender, files: displayFiles, isMe: false, totalSize: Number(totalSize) || 0 });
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
    // Step 3: On approval, first download the compressed package into memory (no OS file-picker on .dmg/archives)
    for (const f of safeFiles) {
      const st = fileStates.get(f.fileId);
      st.writable = null;
      st.chunks = [];
      st.mode = "download";
    }

    attachReceiverTransferControls(batchId, ui);
    ui.track.classList.remove("hidden");
    const rNames = safeFiles.map(f => `${f.name} (${formatBytes(f.size)})`).join(", ");
    const rCipher = CryptoLayer.getFileCipher ? CryptoLayer.getFileCipher() : "AES-GCM-256";
    const rRoute = await detectConnectionRoute(pc);
    addSystemMessage(`Receiving ${safeFiles.length} file(s): ${rNames} | Cipher: ${rCipher} | Route: ${rRoute}`);
    ui.statusEl.textContent = "Accepted — waiting for encrypted chunks...";
    try {
      const offeredCipher = msg.cipher || CryptoLayer.getFileCipher();
      const dcReady = Boolean(dataChannel && dataChannel.readyState === "open" && CryptoLayer.isReady());
      const rxBatch = incomingBatches.get(batchId);
      if (rxBatch) {
        rxBatch.offeredCipher = offeredCipher;
        rxBatch.activeCipher = offeredCipher;
      }
      if (dcReady) {
        const senderSigOk = msg.cipherAttest
          ? await CryptoLayer.verifyCipherAttestation(batchId, offeredCipher, msg.cipherAttest.sigB64)
          : false;
        await CryptoLayer.setFileCipher(offeredCipher);
        syncCipherSelectUI(offeredCipher);
        const rxAttest = await CryptoLayer.createCipherAttestation(batchId, offeredCipher);
        await sendEncryptedControl({
          kind: "file-accept",
          batchId,
          cipher: offeredCipher,
          senderSigOk,
          cipherAttest: rxAttest,
          acceptedFileIds: safeFiles.map(f => f.fileId)
        });
      } else if (msg.groupId || sender) {
        const senderKey = String(sender || "").trim().toLowerCase();
        const acceptedFileIds = safeFiles.map(f => f.fileId);
        const list = pendingFileAccepts.get(senderKey) || [];
        list.push({ batchId, offeredCipher, acceptedFileIds });
        pendingFileAccepts.set(senderKey, list);
        ui.statusEl.textContent = "Accepted via signaling — reconnecting P2P to receive chunks...";
        sendSignal({
          type: "group-file-accept",
          to: sender,
          from: currentUser?.email,
          batchId,
          groupId: msg.groupId || null,
          cipher: offeredCipher,
          acceptedFileIds,
          needsReconnect: true
        });
        addSystemMessage(`Accepted file offer (${batchId.slice(0, 8)}) via signaling; queued for auto-send on P2P reconnect.`);
      } else {
        throw new Error("Encrypted channel is not open.");
      }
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
    archived: Boolean(msg.archived),
    originalFiles: Array.isArray(msg.originalFiles) ? msg.originalFiles : null,
    totalSize: Number(totalSize) || 0,
    totalReceived: 0,
    ui
  });
  if (ringSoundEnabled) playRingBeepOnce();
  showToast(`${getDisplayName(sender)} wants to send ${safeFiles.length} encrypted file(s).`, 4000);
}

const unknownBatchWarnMap = new Map(); // batchId -> { lastLogTs, suppressed, cancelSent }
let decryptErrSuppressedCount = 0;
let lastDecryptErrLogTs = 0;
let consecutiveDecryptErrs = 0;
let consecutiveDecryptErrEpoch = -1;
let decryptCutoffEpoch = -1;

async function handleIncomingBinaryFrame(arrayBuffer) {
  const frameEpoch = dcEpoch;
  if (decryptCutoffEpoch === frameEpoch) {
    return;
  }
  let plainEnv;
  try {
    plainEnv = await CryptoLayer.decryptFileChunk(arrayBuffer, "SC-FILE-CHUNK-V1");
  } catch (err) {
    const now = Date.now();
    const hdrByte = arrayBuffer && arrayBuffer.byteLength > 0
      ? new Uint8Array(arrayBuffer instanceof ArrayBuffer ? arrayBuffer : arrayBuffer.buffer, 0, 1)[0]
      : null;
    if (now - lastDecryptErrLogTs > 5000) {
      const suppressed = decryptErrSuppressedCount;
      decryptErrSuppressedCount = 0;
      lastDecryptErrLogTs = now;
      ErrorLogger.capture("CRYPTO", "Failed to decrypt incoming file chunk", {
        error: err?.name || err?.message || String(err),
        message: err?.message || "",
        byteLength: arrayBuffer?.byteLength,
        headerByte: hdrByte !== null ? `0x${hdrByte.toString(16)}` : null,
        negotiatedCipher: CryptoLayer.getFileCipher ? CryptoLayer.getFileCipher() : null,
        fingerprint: CryptoLayer.getFingerprint ? CryptoLayer.getFingerprint() : null,
        dcEpoch: frameEpoch,
        suppressedSinceLastLog: suppressed
      });
    } else {
      decryptErrSuppressedCount++;
    }
    if (consecutiveDecryptErrEpoch !== frameEpoch) {
      consecutiveDecryptErrEpoch = frameEpoch;
      consecutiveDecryptErrs = 0;
    }
    consecutiveDecryptErrs++;
    if (consecutiveDecryptErrs >= 10) {
      decryptCutoffEpoch = frameEpoch;
      for (const [bId, b] of incomingBatches.entries()) {
        b.ui.actionsEl.innerHTML = "";
        b.ui.statusEl.textContent = "Transfer failed: repeated chunk decryption errors (reconnect and retry)";
        ErrorLogger.warn("FILE", `Closing incoming batch ${bId} (reason=decrypt-error-cutoff)`);
        sendEncryptedControl({ kind: "file-cancel", batchId: bId }).catch(() => {});
        for (const [, st] of b.files.entries()) {
          st.failedError = "Repeated chunk decryption errors";
          if (st.writable) { try { await st.writable.abort(); } catch {} st.writable = null; }
          st.chunks = [];
        }
        incomingBatches.delete(bId);
      }
      consecutiveDecryptErrs = 0;
    }
    return;
  }
  consecutiveDecryptErrs = 0;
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
    const nowTs = Date.now();
    const uKey = String(header.batchId || "unknown");
    const rec = unknownBatchWarnMap.get(uKey) || { lastLogTs: 0, suppressed: 0, cancelSent: false };
    if (nowTs - rec.lastLogTs > 5000) {
      const sup = rec.suppressed;
      rec.suppressed = 0;
      rec.lastLogTs = nowTs;
      ErrorLogger.warn("FILE", `Received chunk for unknown/closed batch ${header.batchId}` + (sup > 0 ? ` (${sup} suppressed)` : ""));
    } else {
      rec.suppressed++;
    }
    if (!rec.cancelSent && header.batchId) {
      rec.cancelSent = true;
      sendEncryptedControl({ kind: "file-cancel", batchId: header.batchId }).catch(() => {});
    }
    unknownBatchWarnMap.set(uKey, rec);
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
  const hdrByte = new Uint8Array(arrayBuffer instanceof ArrayBuffer ? arrayBuffer : arrayBuffer.buffer, 0, 1)[0];
  const negotiatedCipher = CryptoLayer.getFileCipher ? CryptoLayer.getFileCipher() : null;
  batch.activeCipher = batch.verifiedCipher || negotiatedCipher || (hdrByte === 0x02 ? "AES-CTR-256" : hdrByte === 0x03 ? "AES-GCM-128" : "AES-GCM-256");
  if (!batch.recvStartTs) { batch.recvStartTs = Date.now(); batch.lastSampleTs = batch.recvStartTs; batch.lastSampleBytes = 0; }
  if (!batch.routeLabel || batch.routeLabel === "Detecting...") {
    detectConnectionRoute(pc).then(r => { batch.routeLabel = r; }).catch(() => {});
  }
  const rxNow = Date.now();
  if (!batch.lastStatsUiTs) batch.lastStatsUiTs = 0;
  if (rxNow - (batch.lastSampleTs || batch.recvStartTs) >= 1000 || batch.totalReceived >= batch.totalSize || batch.lastStatsUiTs === 0) {
    const rxWinSec = Math.max(0.2, (rxNow - (batch.lastSampleTs || batch.recvStartTs)) / 1000);
    const dnBps = batch.paused ? 0 : Math.max(0, (batch.totalReceived - (batch.lastSampleBytes || 0)) / rxWinSec);
    batch.lastSampleTs = rxNow;
    batch.lastSampleBytes = batch.totalReceived;
    batch.lastStatsUiTs = rxNow;
    updateFileCardStats(batch.ui, {
      speedLabel: "↓",
      bytesPerSec: dnBps,
      remainingBytes: Math.max(0, batch.totalSize - batch.totalReceived),
      transferredBytes: batch.totalReceived,
      totalBytes: batch.totalSize,
      cipher: batch.activeCipher,
      route: batch.routeLabel || "Direct P2P"
    });
  }
  batch.ui.statusEl.textContent = `Receiving encrypted: ${st.name} (${pct}%)`;
}

async function handleIncomingFileComplete(msg) {
  ErrorLogger.logAction("FILE_COMPLETE_IN", msg?.batchId || "unknown", { fileId: msg?.fileId, expectedChunks: msg?.expectedChunks, totalBytes: msg?.totalBytes });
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

    // Buffer into Blob, verify SHA-256, and if .scpak archive, verify HMAC signature & unpack to original files
    const blob = new Blob(st.chunks, { type: st.type || "application/octet-stream" });
    st.chunks = [];
    const rawBuf = new Uint8Array(await blob.arrayBuffer());
    if (sha256 && rawBuf.byteLength <= FILE_HASH_MAX_BYTES) {
      const actualHash = await computeSha256Hex(rawBuf);
      if (actualHash !== sha256) {
        throw new Error("SHA-256 integrity mismatch — file rejected.");
      }
    }

    let targetsToSave = [{ blob, saveName: st.saveName || st.name, isPackage: false }];
    if (batch.archived || (st.name && st.name.endsWith(".scpak"))) {
      const secretBytes = CryptoLayer.getRawSecret ? CryptoLayer.getRawSecret() : null;
      const unpacked = await verifyAndUnpackArchive(rawBuf, secretBytes);
      if (!unpacked.verified || !Array.isArray(unpacked.files) || unpacked.files.length === 0) {
        throw new Error("Archive signature verification failed or empty archive.");
      }
      targetsToSave = unpacked.files.map(uf => ({
        blob: new Blob([uf.bytes], { type: uf.type || "application/octet-stream" }),
        saveName: sanitizeFileName(uf.name),
        isPackage: true
      }));
      addSystemMessage(`Authenticated HMAC-SHA256 signature & unpacked ${targetsToSave.length} original file(s).`);
    }

    st.handedToSave = true;
    const saveName = targetsToSave[0].saveName;
    await sendEncryptedControl({ kind: "file-received", batchId, fileId, ok: true, verified: true, cipher: batch.activeCipher || CryptoLayer.getFileCipher() }).catch(() => {});
    addSystemMessage(`Received ${targetsToSave.map(t => t.saveName).join(", ")} (${formatBytes(st.size)}) | Cipher: ${batch.activeCipher || CryptoLayer.getFileCipher()} | Route: ${batch.routeLabel || "Direct P2P"}`);
    batch.ui.statusEl.textContent = `Choose where to save ${saveName}...`;

    // Queue OS Save-As dialogs separately from dcMessageQueue so P2P heartbeats & chat keep flowing!
    saveDialogQueue = saveDialogQueue
      .then(async () => {
        try {
          for (const tgt of targetsToSave) {
            if (chrome.downloads && typeof chrome.downloads.download === "function") {
              const dlId = await saveBlobWithChromeDownloads(tgt.blob, tgt.saveName);
              st.downloadId = dlId;
              markFileRowOpenable(batch, { ...st, fileId: st.fileId, name: tgt.saveName, saveName: tgt.saveName }, dlId);
            } else {
              const url = URL.createObjectURL(tgt.blob);
              const a = document.createElement("a");
              a.href = url;
              a.download = tgt.saveName;
              a.click();
              setTimeout(() => URL.revokeObjectURL(url), 15000);
            }
          }
          st.saved = true;
          await sendEncryptedControl({ kind: "file-saved", batchId, fileId, ok: true }).catch(() => {});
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

function clearPendingTransfers(reason = "connection-closed") {
  if (outgoingBatches.size > 0 || incomingBatches.size > 0) {
    ErrorLogger.warn("FILE", `Clearing pending transfers (reason=${reason}, out=${outgoingBatches.size}, in=${incomingBatches.size})`);
  }
  for (const [batchId, batch] of outgoingBatches.entries()) {
    if (!batch.cancelled && activePeerEmail) {
      persistInterruptedTransferState({
        batchId,
        direction: "upload",
        peerEmail: activePeerEmail,
        fileNames: Array.from(batch.files.values()).map(f => f.name),
        totalSize: batch.totalSize,
        bytesDone: batch.lastSentBytes || 0,
        lastChunkIndex: batch.lastChunkIndex ?? -1,
        savedAt: new Date().toISOString()
      });
    }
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

// Attach menu popover handles #attachFileBtn clicks

$("fileInput").addEventListener("change", async (e) => {
  const files = e.target.files;
  if (!files || files.length === 0) return;
  const filePass = (prompt("Optional passcode for these file(s) (leave blank for standard transfer):") || "").trim();
  if (filePass && dataChannel && dataChannel.readyState === "open" && CryptoLayer.isReady()) {
    const f = files[0];
    if (f.size <= 25 * 1024 * 1024) {
      const id = crypto.randomUUID();
      const passHash = await sha256Text(filePass);
      const b64 = toB64(new Uint8Array(await f.arrayBuffer()));
      const enc = await CryptoLayer.encryptText(JSON.stringify({
        kind: "passcode-media",
        id,
        snippetKind: "file",
        sender: currentUser.email,
        passHash,
        attachment: { name: sanitizeFileName(f.name), size: f.size, type: f.type || "application/octet-stream", dataB64: b64 }
      }));
      dataChannel.send(enc);
      addChatMessage({ id, sender: currentUser.email, text: `[Passcode-protected file sent: ${f.name}]`, isMe: true, status: "sent" });
      showToast("Sent passcode-protected file envelope.");
      return;
    }
  }
  handleSelectedFilesToSend(files);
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
  $("menuBar").classList.add("hidden");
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

function isBenignPeerCloseError(errObj) {
  if (!errObj) return false;
  const cause = errObj.sctpCauseCode;
  const detail = String(errObj.errorDetail || "").toLowerCase();
  const msg = String(errObj.message || "").toLowerCase();
  // RFC 9260 / RFC 4960 Cause Code 12 = User-Initiated Abort (fired by Chromium dcSCTP
  // as OperationError: "User-Initiated Abort, reason=Close called" when the remote peer closes pc/tab/panel).
  if (cause === 12 && (detail === "sctp-failure" || !detail)) return true;
  if (msg.includes("user-initiated abort")) return true;
  return false;
}

function detachHandlers(target) {
  if (!target) return;
  try {
    target.onopen = null;
    target.onclose = null;
    target.onerror = null;
    target.onmessage = null;
    target.onicecandidate = null;
    target.onconnectionstatechange = null;
    target.oniceconnectionstatechange = null;
    target.ontrack = null;
    target.ondatachannel = null;
  } catch {}
}

function detachAndCloseDataChannel(targetDc) {
  if (!targetDc) return;
  detachHandlers(targetDc);
  try {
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
      const otherOpenChs = getOpenPeerChannels().filter(c => c.dc !== watchDc);
      const meshRemotes = (typeof ConferenceMesh !== "undefined" && ConferenceMesh?.getRemotePeers)
        ? ConferenceMesh.getRemotePeers()
        : [];
      if (otherOpenChs.length > 0 || meshRemotes.length > 0 || peerConnections.size > 0) {
        stopP2pWatchdog();
        const promoted = otherOpenChs[0] || null;
        if (promoted) {
          activePeerEmail = promoted.email;
          dataChannel = promoted.dc;
          if (promoted.pc) pc = promoted.pc;
          startP2pWatchdog();
        }
        ErrorLogger.warn("WEBRTC", `Watchdog deferred teardown (remainingCh=${otherOpenChs.length}, meshPeers=${meshRemotes.length})`);
        addSystemMessage("Active peer channel dropped — keeping conference mesh & relay alive.");
        return;
      }
      stopP2pWatchdog();
      ErrorLogger.warn("WEBRTC", `Watchdog teardown (dc=${watchDc?.readyState}, pc=${watchPc?.connectionState}, crypto=${CryptoLayer.isReady()})`);
      await terminateAllConnections(false, true);
      addSystemMessage("Secure connection lost. Torn down.");
      return;
    }

    // Do not falsely time out while saturating a slow uplink during active encrypted file transfer
    const sendingLargeFile = (activeOutgoingSending || groupMeshState.pendingConnect.size > 0) && watchPc && watchPc.iceConnectionState !== "closed";
    const elapsedSinceActivity = lastPeerActivityTs > 0 ? (Date.now() - lastPeerActivityTs) : 0;
    if (!sendingLargeFile && lastPeerActivityTs > 0 && elapsedSinceActivity > P2P_TIMEOUT_MS) {
      stopP2pWatchdog();
      ErrorLogger.warn("WEBRTC", `Peer heartbeat timeout after ${elapsedSinceActivity}ms`);
      await terminateAllConnections(false, true);
      addSystemMessage("Peer unresponsive (heartbeat timeout). Connection torn down.");
      showToast("Peer disconnected — secure session ended.");
      return;
    }

    try {
      const pingPayload = JSON.stringify({ kind: "ping", ts: Date.now() });
      const encrypted = await CryptoLayer.encryptText(pingPayload, activePeerEmail || null);
      if (pc !== watchPc || dataChannel !== watchDc || watchDc.readyState !== "open") return;
      watchDc.send(encrypted);
    } catch (err) {
      if (pc !== watchPc || dataChannel !== watchDc) return;
      stopP2pWatchdog();
      ErrorLogger.capture("WEBRTC", "Heartbeat send failed on DataChannel", err);
      await terminateAllConnections(false, true);
      addSystemMessage("Secure channel send failed. Connection torn down.");
    }
  }, P2P_PING_INTERVAL_MS);
}

// --- Terminate All Open Connections (Two-Phase Graceful SCTP Shutdown) ---
async function terminateAllConnections(notifyPeer = true, immediateClose = false) {
  stopP2pWatchdog();
  clearPendingTransfers();
  clearOutgoingRequestTimer();
  callTerminatedState = true;
  clearGroupCallStateHard();
  ConferenceMesh.reset();

  const oldPc = pc;
  const oldDc = dataChannel;
  const peerEmail = activePeerEmail;
  const wasCryptoReady = CryptoLayer.isReady();

  // Detach global state & bump epochs immediately so stale callbacks cannot touch future sessions
  dataChannel = null;
  dcEpoch++;
  dcMessageQueue = Promise.resolve();
  pc = null;
  const myPcEpoch = ++pcEpoch;
  pendingIceCandidates = [];
  pendingUnreadPeerIds.clear();
  activePeerEmail = null;

  detachHandlers(oldDc);
  detachHandlers(oldPc);

  if (notifyPeer && peerEmail) {
    // 1. Out-of-band signaling hangup
    sendSignal({ type: "hangup", to: peerEmail, from: currentUser?.email });
    // 2. In-band encrypted hangup on the ordered DataChannel so the peer marks closure
    //    as intentional even if it arrives before the WebSocket message
    if (oldDc && oldDc.readyState === "open" && wasCryptoReady) {
      try {
        const encHangup = await CryptoLayer.encryptText(JSON.stringify({ kind: "hangup" }));
        if (oldDc.readyState === "open") {
          oldDc.send(encHangup);
        }
      } catch {}
    }
  }

  // Close DataChannel first so dcSCTP initiates a graceful stream close before transport teardown
  if (oldDc && oldDc.readyState !== "closed") {
    try { oldDc.close(); } catch {}
  }

  // Reset call media & UI right away without blocking on the delayed pc.close()
  if (pcEpoch === myPcEpoch) {
    resetCallMediaAndUI(oldPc);
    $("consentBanner").classList.add("hidden");
    pendingConsent = null;
  } else {
    stopAllLocalTracks();
  }

  await closeAllOpenSessions();

  if (pcEpoch === myPcEpoch) {
    CryptoLayer.reset();
    updatePqcIndicator(false);
  }

  // Briefly delay pc.close() on peer-notifying teardown so the remote peer receives
  // the hangup control frame and graceful DC close before the SCTP transport aborts.
  if (oldPc) {
    if (notifyPeer && !immediateClose && oldDc) {
      setTimeout(() => {
        try { oldPc.close(); } catch {}
      }, 180);
    } else {
      try { oldPc.close(); } catch {}
    }
  }
}

async function forceReloadExtension() {
  await terminateAllConnections(true, false);
  handleLockVault(true);
  // Brief grace period so WS/DC hangup & graceful close flush before reloading the worker
  await new Promise((r) => setTimeout(r, 220));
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
  try {
    chrome.runtime.sendMessage({ type: "GOOGLE_LOGIN" }, async (res) => {
      if (chrome.runtime.lastError) {
        $("authStatus").textContent = "Login failed: " + chrome.runtime.lastError.message;
        return;
      }
      if (!res?.ok || !res.profile) {
        $("authStatus").textContent = "Login failed: " + (res?.error || "Unknown");
        return;
      }
      currentUser = res.profile;
      try {
        await storageReadyPromise.catch(() => {});
        await Vault.setLocal("manualLogout", false);
        await Vault.setLocal("savedUser", currentUser);
        await Vault.setLocal("savedServerUrl", ($("serverUrl")?.value || DEFAULT_SIGNALING_URL).trim());
      } catch (stErr) {
        ErrorLogger.warn("AUTH", "Vault save during login degraded", stErr);
      }
      await enterApp();
    });
  } catch (err) {
    $("authStatus").textContent = "Login error: " + (err?.message || String(err));
  }
});

$("bioUnlockBtn").addEventListener("click", async () => {
  await storageReadyPromise;
  const savedUser = await Vault.getLocal("savedUser", null);
  const { bioCredId } = await chrome.storage.local.get(["bioCredId"]);
  if (!savedUser || savedUser.authType === "non-gmail-2fa") {
    $("authStatus").textContent = "Sign in with Google once first, or use the Non-Gmail 2FA options below.";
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
    await Vault.setLocal("manualLogout", false);
    await Vault.setLocal("savedServerUrl", $("serverUrl").value.trim());
    enterApp();
  } catch (err) {
    $("authStatus").textContent = "Biometric failed: " + err.message;
  }
});

$("logoutBtn").addEventListener("click", async () => {
  const wasNonGmail = Boolean(currentUser && currentUser.authType === "non-gmail-2fa");
  broadcastPresenceOffline();
  await terminateAllConnections(true, false);
  handleLockVault(true);
  await new Promise((r) => setTimeout(r, 120));
  closeSignalingSocket();
  currentUser = null;
  activePeerEmail = null;
  selectedContactChipEmail = null;
  pendingEmailOtp = null;
  await Vault.setLocal("manualLogout", true);
  await Vault.removeLocal("autoResumeOnce");
  if (wasNonGmail) {
    await Vault.removeLocal("savedUser");
    $("authStatus").textContent = "Signed out. Automatic login paused until you sign in again.";
  } else {
    $("authStatus").textContent = "Signed out. Automatic login paused until you sign in again.";
  }
  $("emailOtpVerifyBox").classList.add("hidden");
  $("emailOtpInput").value = "";
  $("borderAccountInfo").classList.add("hidden");
  $("userEmail").textContent = "Not signed in";
  document.title = "Secure Comm";
  renderNonGmailHistory();
  $("appSection").classList.add("hidden");
  $("authSection").classList.remove("hidden");
  checkForUpdatesSilently().catch(() => {});
  $("chatLog").innerHTML = "";
  $("signalLog").innerHTML = "";
});


if ($("addUserTopBtn")) {
  $("addUserTopBtn").addEventListener("click", async () => {
    const raw = ($("peerEmailInput")?.value || "").trim();
    const target = isValidEmailAddress(raw) ? raw : (prompt("Enter email address to add to active conference:") || "").trim();
    if (!target) return;
    await ConferenceMesh.addContactToActiveConnection(target);
  });
}
if ($("addCallUserBtn")) {
  $("addCallUserBtn").addEventListener("click", async () => {
    const raw = ($("peerEmailInput")?.value || "").trim();
    const target = isValidEmailAddress(raw) ? raw : (prompt("Enter email address to add to active call:") || "").trim();
    if (!target) return;
    await ConferenceMesh.addContactToActiveConnection(target);
  });
}

window.addEventListener("beforeunload", () => {
  broadcastPresenceOffline();
  if (activePeerEmail) {
    sendSignal({ type: "hangup", to: activePeerEmail, from: currentUser?.email });
  }
  if (dataChannel) {
    detachAndCloseDataChannel(dataChannel);
    dataChannel = null;
  }
  handleLockVault(true);
  closeAllOpenSessions();
});

// --- Signaling ---
async function enterApp() {
  if (!currentUser || !currentUser.email) return;
  $("authSection")?.classList.add("hidden");
  $("appSection")?.classList.remove("hidden");
  $("userEmail").textContent = currentUser.email;
  $("userEmail").title = currentUser.email;
  $("borderAccountInfo").classList.remove("hidden");
  document.title = `Secure Comm — ${currentUser.email}`;
  updatePqcIndicator(false);

  try {
    await detectHardware();
    nicknames = (await Vault.getLocal("nicknames", {})) || {};
    callHistory = (await Vault.getLocal("callHistory", [])) || [];
    importedContacts = (await Vault.getLocal("importedContacts", [])) || [];
    renderHistoryChips();
  } catch (err) {
    ErrorLogger.warn("AUTH", "Non-fatal state load warning during sign-in", err);
  }

  connectSignaling();
  checkForUpdatesSilently().catch(() => {});
  // Silently flush any locally queued encrypted sessions to Google Drive if authorized
  Vault.syncPendingToDrive(currentUser.email, false).catch(() => {});

  setTimeout(() => {
    const input = $("msgInput");
    if (input) input.focus();
  }, 50);
}

function stopWsKeepalive() {
  if (wsKeepaliveTimer) {
    clearInterval(wsKeepaliveTimer);
    wsKeepaliveTimer = null;
  }
}

function startWsKeepalive(targetWs) {
  stopWsKeepalive();
  wsKeepaliveTimer = setInterval(() => {
    if (ws !== targetWs || !targetWs || targetWs.readyState !== WebSocket.OPEN) {
      stopWsKeepalive();
      return;
    }
    try {
      targetWs.send(JSON.stringify({ type: "ping", ts: Date.now() }));
    } catch {
      stopWsKeepalive();
    }
  }, WS_KEEPALIVE_INTERVAL_MS);
}

function closeSignalingSocket() {
  intentionalWsClose = true;
  stopWsKeepalive();
  stopSoftPingPoller();
  stopRelayPoller();
  clearOutgoingRequestTimer();
  clearIncomingConsentTimer();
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
  wsConnectAttemptTs = Date.now();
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
    wsConsecutiveDrops = 0;
    wsSuppressedErrors = 0;
    wsSuppressedCloses = 0;
    $("connDot").classList.add("online");
    sendSignal({ type: "register", email: currentUser.email, deviceId: myDeviceId, deviceLabel: myDeviceLabel });
    sendSignal({ type: "device-hello", email: currentUser.email, deviceId: myDeviceId, deviceLabel: myDeviceLabel });
    ErrorLogger.logAction("SIGNAL", "register_and_device_hello", { email: currentUser.email, deviceId: myDeviceId, label: myDeviceLabel });
    startWsKeepalive(currentWs);
    startSoftPingPoller();
    startRelayPoller();
    setTimeout(() => {
      broadcastPresenceStatus();
      softPingAllContacts();
      pollPendingRelays();
    }, 400);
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
    stopWsKeepalive();
    $("connDot").classList.remove("online");
    ws = null;
    if (intentionalWsClose || !currentUser) return;
    wsConsecutiveDrops++;
    const elapsedMs = wsConnectAttemptTs > 0 ? (Date.now() - wsConnectAttemptTs) : -1;
    const nowTs = Date.now();
    if (event && event.code && event.code !== 1000 && event.code !== 1001) {
      if (event.code !== 1006 || wsConsecutiveDrops === 1 || (nowTs - wsLastCloseLogTs) >= WS_LOG_THROTTLE_MS) {
        const sup = wsSuppressedCloses;
        wsSuppressedCloses = 0;
        wsLastCloseLogTs = nowTs;
        ErrorLogger.warn(
          "SIGNAL",
          `WebSocket closed unexpectedly (code=${event.code}, reason=${event.reason || "none"})` + (sup > 0 ? ` [${sup} suppressed]` : ""),
          {
            wasClean: Boolean(event.wasClean),
            dropCount: wsConsecutiveDrops,
            elapsedMs,
            online: navigator.onLine,
            nextRetryMs: wsReconnectDelay
          }
        );
      } else {
        wsSuppressedCloses++;
      }
    }
    const jitterMs = Math.floor(Math.random() * 1500);
    const delayWithJitter = wsReconnectDelay + jitterMs;
    if (wsConsecutiveDrops <= 3 || wsConsecutiveDrops % 5 === 0) {
      addSystemMessage(`Signaling disconnected (drop #${wsConsecutiveDrops}, code=${event?.code ?? "?"}). Reconnecting in ${Math.round(delayWithJitter / 1000)}s...`);
    }
    wsReconnectTimer = setTimeout(() => {
      wsReconnectDelay = Math.min(wsReconnectDelay * 2, 15000);
      connectSignaling();
    }, delayWithJitter);
  };

  currentWs.onerror = () => {
    if (ws !== currentWs) return;
    const nowTs = Date.now();
    const elapsedMs = wsConnectAttemptTs > 0 ? (nowTs - wsConnectAttemptTs) : -1;
    if (wsConsecutiveDrops === 0 || (nowTs - wsLastErrorLogTs) >= WS_LOG_THROTTLE_MS) {
      const sup = wsSuppressedErrors;
      wsSuppressedErrors = 0;
      wsLastErrorLogTs = nowTs;
      const lvl = wsConsecutiveDrops === 0 ? ErrorLogger.capture : ErrorLogger.warn;
      lvl(
        "SIGNAL",
        `WebSocket error on ${url}` + (sup > 0 ? ` [${sup} suppressed]` : ""),
        {
          readyState: currentWs.readyState,
          dropCount: wsConsecutiveDrops + 1,
          elapsedMs,
          online: navigator.onLine
        }
      );
      // Run one lightweight HTTPS probe to distinguish offline/TLS/Cloud Run 4xx-5xx from WS upgrade failure
      if (wsConsecutiveDrops === 0 || wsConsecutiveDrops === 3) {
        const probeUrl = url.replace(/^wss:/i, "https:").replace(/^ws:/i, "http:");
        fetch(probeUrl, { method: "GET", mode: "no-cors", cache: "no-store" })
          .then((res) => {
            ErrorLogger.warn("SIGNAL_DIAG", `HTTP probe reached ${probeUrl} (type=${res.type}, status=${res.status}) — likely WebSocket upgrade/Cloud Run issue.`);
          })
          .catch((probeErr) => {
            ErrorLogger.warn("SIGNAL_DIAG", `HTTP probe FAILED for ${probeUrl} (${probeErr?.message || probeErr}) — server unreachable, DNS, or TLS issue.`);
          });
      }
    } else {
      wsSuppressedErrors++;
    }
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
  const peerLower = String(peerEmail || "").trim().toLowerCase();
  const isGroupMesh = Boolean(activeGroupCallId || (peerLower && groupMeshState.members.has(peerLower)) || getSelectedGroup());
  const existingForPeer = peerLower ? peerConnections.get(peerLower) : null;
  if (existingForPeer) {
    if (existingForPeer.dc) detachAndCloseDataChannel(existingForPeer.dc);
    if (existingForPeer.pc) detachAndClosePc(existingForPeer.pc);
    peerConnections.delete(peerLower);
  }
  if (!isGroupMesh) {
    if (dataChannel) {
      detachAndCloseDataChannel(dataChannel);
      dataChannel = null;
      dcEpoch++;
    }
    if (pc) {
      detachAndClosePc(pc);
      pc = null;
    }
  } else if (activePeerEmail && activePeerEmail.toLowerCase() !== peerLower) {
    const prevKey = activePeerEmail.toLowerCase();
    if (!peerConnections.has(prevKey) && (pc || dataChannel)) {
      setPeerTransport(prevKey, { pc, dc: dataChannel, epoch: pcEpoch, ready: Boolean(dataChannel?.readyState === "open") });
    }
  }
  const localEpoch = ++pcEpoch;
  pendingIceCandidates = [];
  activePeerEmail = peerEmail;
  const localPc = new RTCPeerConnection({ ...STUN_CONFIG, encodedInsertableStreams: true });
  pc = localPc;
  if (peerLower) {
    setPeerTransport(peerLower, { pc: localPc, dc: null, epoch: localEpoch, ready: false });
  }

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
      await terminateAllConnections(false, true);
      addSystemMessage("Secure P2P connection closed.");
    }
  };

  localPc.onconnectionstatechange = () => {
    ErrorLogger.logAction("PC_STATE", peerEmail, { connectionState: localPc.connectionState, signalingState: localPc.signalingState });
    if (pc === localPc) handlePeerDropState(localPc.connectionState);
  };
  localPc.oniceconnectionstatechange = () => {
    ErrorLogger.logAction("ICE_STATE", peerEmail, { iceConnectionState: localPc.iceConnectionState });
    if (pc === localPc) handlePeerDropState(localPc.iceConnectionState);
  };
  localPc.ontrack = (e) => {
    if (pc !== localPc) return;
    CryptoLayer.attachReceiverTransform(e.receiver);
    const track = e.track;
    if (track && !boundRemoteTracks.has(track)) {
      boundRemoteTracks.add(track);
      track.addEventListener("unmute", () => {
        if (pc === localPc && inCall) syncRemoteMediaElements(localPc);
      });
      track.addEventListener("ended", () => {
        if (pc === localPc && inCall) syncRemoteMediaElements(localPc);
      });
    }
    if (track?.kind === "video" && inCall && (videoEnabled || remoteVideoActive)) {
      remoteVideoActive = true;
      upgradeActiveSessionMode("Video Call");
    }
    if (inCall) {
      syncRemoteMediaElements(localPc);
      if (e.streams && e.streams[0]) renderRemoteMeshTile(peerEmail, e.streams[0]);
    }
  };
  localPc.ondatachannel = (e) => {
    if (pc !== localPc) return;
    setupDataChannel(e.channel, "Chat", peerEmail);
  };
  return localPc;
}

function setupDataChannel(dc, modeLabel = "Chat", peerEmail = null) {
  const dcPeerEmail = String(peerEmail || activePeerEmail || "").trim().toLowerCase() || null;
  const isGroupMesh = Boolean(activeGroupCallId || (dcPeerEmail && groupMeshState.members.has(dcPeerEmail)) || getSelectedGroup());
  if (dataChannel && dataChannel !== dc) {
    if (isGroupMesh && activePeerEmail && activePeerEmail.toLowerCase() !== dcPeerEmail) {
      registerPeerSession(activePeerEmail, {
        pc,
        dc: dataChannel,
        cryptoReady: CryptoLayer.isReady(activePeerEmail),
        suite: CryptoLayer.getSuite(activePeerEmail),
        fingerprint: CryptoLayer.getFingerprint(activePeerEmail)
      });
    } else {
      detachAndCloseDataChannel(dataChannel);
    }
  }
  dataChannel = dc;
  const localDc = dc;
  const myDcEpoch = ++dcEpoch;
  if (dcPeerEmail) {
    setPeerTransport(dcPeerEmail, { dc: localDc, epoch: myDcEpoch, ready: localDc.readyState === "open" });
  }
  decryptCutoffEpoch = -1;
  dcMessageQueue = Promise.resolve();

  localDc.binaryType = "arraybuffer";
  try {
    localDc.bufferedAmountLowThreshold = DC_LOW_WATER;
  } catch {}

  localDc.onopen = async () => {
    if (localDc.readyState !== "open") return;
    lastPeerActivityTs = Date.now();
    if (dcPeerEmail) {
      setPeerTransport(dcPeerEmail, { pc, dc: localDc, epoch: myDcEpoch, ready: true, lastActivityTs: lastPeerActivityTs });
    }
    if (activePeerEmail) {
      const pLower = String(activePeerEmail).trim().toLowerCase();
      verifiedPqPeers.add(pLower);
      pqRehandshakeAttempts.delete(pLower);
    }
    syncCipherLockUI();
    addSystemMessage(`Secure PQC connection open with ${getDisplayName(activePeerEmail)}`);
    startP2pWatchdog();
    cipherHandshakeDone = false;
    const sessionCipher = getActiveSelectedCipher();
    await CryptoLayer.setFileCipher(sessionCipher);
    const selOpen = $("cipherSelect");
    if (selOpen) selOpen.value = sessionCipher;
    syncCipherSelectUI(sessionCipher);
    if (activePeerEmail) {
      sendSignal({ type: "group-cipher-sync", to: activePeerEmail, from: currentUser?.email, cipher: sessionCipher, epoch: cipherEpoch, groupId: activeGroupId || null, callId: activeGroupCallId || null, reason: "dc-open" });
    }
    setTimeout(() => {
      if (dataChannel && dataChannel.readyState === "open" && CryptoLayer.isReady() && !cipherHandshakeDone) {
        const nonce = `${myDeviceId}-${++cipherEpoch}-${Date.now().toString(36)}`;
        lastHandshakeNonce = nonce;
        sendEncryptedControl({ kind: "cipher-handshake", cipher: getActiveSelectedCipher(), epoch: cipherEpoch, nonce }).catch(() => {});
      }
    }, 150);
    updateActiveConnectionBanner();
    const inGroupHandshake = groupMeshState.members.size > 0 && groupMeshState.connected.size < groupMeshState.members.size;
    if (!inGroupHandshake) {
      setTimeout(() => runBackgroundCipherProbe(myDcEpoch), 600);
    }
    if (!activeSessionId) {
      await startHistorySession(activePeerEmail, modeLabel);
    }
    if (activePeerEmail) {
      const pKey = String(activePeerEmail).trim().toLowerCase();
      const queued = pendingFileAccepts.get(pKey);
      if (queued && queued.length > 0) {
        pendingFileAccepts.delete(pKey);
        for (const q of queued) {
          try {
            await CryptoLayer.setFileCipher(q.offeredCipher);
            syncCipherSelectUI(q.offeredCipher);
            const rxAttest = await CryptoLayer.createCipherAttestation(q.batchId, q.offeredCipher);
            await sendEncryptedControl({
              kind: "file-accept",
              batchId: q.batchId,
              cipher: q.offeredCipher,
              senderSigOk: false,
              cipherAttest: rxAttest,
              acceptedFileIds: q.acceptedFileIds
            });
            addSystemMessage(`Auto-sent queued file-accept for batch ${String(q.batchId || "").slice(0, 8)} after reconnect.`);
          } catch (err) {
            ErrorLogger.warn("FILE", "Failed to flush queued file-accept", err);
          }
        }
      }
    }
    const input = $("msgInput");
    if (input) input.focus();
  };

  localDc.onclose = async () => {
    const peerKey = dcPeerEmail || String(activePeerEmail || "").trim().toLowerCase();
    const meshRemotes = (typeof ConferenceMesh !== "undefined" && ConferenceMesh?.getRemotePeers)
      ? ConferenceMesh.getRemotePeers()
      : [];
    const hasOtherPeers = peerConnections.size > 1 || meshRemotes.length > 1 || (peerKey && meshRemotes.some(p => p !== peerKey));

    ErrorLogger.warn("WEBRTC", `DataChannel closed (peer=${peerKey || "unknown"}, mesh=${hasOtherPeers}, sending=${activeOutgoingSending}, pc=${pc?.connectionState || "none"}, ice=${pc?.iceConnectionState || "none"})`);

    if (hasOtherPeers && peerKey) {
      closePeerTransport(peerKey);
      groupMeshState.connected.delete(peerKey);
      activeGroupCallParticipants.delete(peerKey);
      if (String(activePeerEmail || "").trim().toLowerCase() === peerKey) {
        const nextPeer = getOpenPeerChannels()[0]?.email || meshRemotes.find(p => p !== peerKey) || null;
        activePeerEmail = nextPeer;
        const nextRec = nextPeer ? getPeerTransport(nextPeer) : null;
        if (nextRec?.dc) dataChannel = nextRec.dc;
        if (nextRec?.pc) pc = nextRec.pc;
      }
      syncGroupFlashingRoster(false);
      renderGroupRosterAndHighlight();
      if (typeof ConferenceMesh !== "undefined" && ConferenceMesh?.syncUI) ConferenceMesh.syncUI();
      updateActiveConnectionBanner();
      addSystemMessage(`Peer ${getDisplayName(peerKey)} DC closed — keeping conference mesh & remaining peers alive.`);
      scheduleGroupMemberReconnect(peerKey);
      return;
    }

    if (dataChannel !== localDc || dcEpoch !== myDcEpoch) return;
    await terminateAllConnections(false, true);
    addSystemMessage("P2P connection closed.");
  };

  let peerInitiatedClose = false;

  localDc.onerror = async (ev) => {
    if (dataChannel !== localDc || dcEpoch !== myDcEpoch) return;
    const errObj = ev?.error || null;
    if (peerInitiatedClose || isBenignPeerCloseError(errObj)) {
      // Normal peer-initiated close (RFC 9260/4960 SCTP Cause Code 12: User-Initiated Abort).
      // Tear down quietly without logging a false ERROR or prompting to report to the developer.
      await terminateAllConnections(false, true);
      addSystemMessage("Peer closed the connection.");
      return;
    }
    ErrorLogger.capture("WEBRTC", `DataChannel error (state=${localDc.readyState})`, {
      name: errObj?.name,
      message: errObj?.message,
      errorDetail: errObj?.errorDetail,
      sctpCauseCode: errObj?.sctpCauseCode,
      bufferedAmount: localDc.bufferedAmount,
      pcState: pc?.connectionState || "none",
      iceState: pc?.iceConnectionState || "none"
    });
    if (localDc.readyState === "closed" || localDc.readyState === "closing") {
      await terminateAllConnections(false, true);
      addSystemMessage("P2P connection error. Torn down.");
    } else {
      addSystemMessage(`DataChannel warning: ${errObj?.message || "transfer error"}`);
    }
  };

  localDc.onmessage = (e) => {
    const rawData = e.data;
    // Process all incoming control + binary frames strictly in arrival order so file-complete
    // NEVER overtakes in-flight disk writes for preceding binary chunks.
    dcMessageQueue = dcMessageQueue
      .then(async () => {
        if (!CryptoLayer.isReady(dcPeerEmail || activePeerEmail) && !CryptoLayer.isReady()) return;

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
          const raw = await CryptoLayer.decryptText(rawData, dcPeerEmail || activePeerEmail);
          data = JSON.parse(raw);
          consecutiveDecryptErrs = 0;
        } catch (err) {
          consecutiveDecryptErrs++;
          lastPeerActivityTs = Date.now();
          ErrorLogger.capture("CRYPTO", "Failed to decrypt incoming DataChannel text message", err);
          if (consecutiveDecryptErrs >= 3 && dataChannel === localDc && dcEpoch === myDcEpoch) {
            consecutiveDecryptErrs = 0;
            const peerKey = String(activePeerEmail || "").trim().toLowerCase();
            if (peerKey && groupMeshState.members.has(peerKey)) {
              const tries = pqRehandshakeAttempts.get(peerKey) || 0;
              CryptoLayer.resetPeer(peerKey);
              verifiedPqPeers.delete(peerKey);
              groupMeshState.connected.delete(peerKey);
              peerSessions.delete(peerKey);
              syncGroupFlashingRoster(false);
              renderGroupRosterAndHighlight();
              syncCipherLockUI();
              if (tries < 1) {
                pqRehandshakeAttempts.set(peerKey, tries + 1);
                addSystemMessage(`ML-KEM key mismatch for ${getDisplayName(peerKey)} — running 1 clean re-handshake.`);
                openPqcTextOffer(peerKey).catch(() => {});
              } else {
                addSystemMessage(`Key mismatch persisted for ${getDisplayName(peerKey)} — scheduled reconnect.`);
                scheduleGroupMemberReconnect(peerKey);
              }
            } else {
              ErrorLogger.warn("CRYPTO", "Repeated decryptText failures — tearing down stale session for clean re-handshake");
              await terminateAllConnections(false, true);
              addSystemMessage("Encryption key mismatch detected — connection reset. Reconnect to re-handshake.");
            }
          }
          return;
        }

        lastPeerActivityTs = Date.now();

        if (data.kind === "ping") {
          lastPeerActivityTs = Date.now();
          try {
            const pongPayload = JSON.stringify({ kind: "pong", ts: data.ts });
            if (dataChannel === localDc && localDc.readyState === "open") {
              localDc.send(await CryptoLayer.encryptText(pongPayload, dcPeerEmail || activePeerEmail));
            }
          } catch {}
          return;
        }
        if (data.kind === "pong") {
          lastPeerActivityTs = Date.now();
          if (activePeerEmail) {
            const sess = peerSessions.get(String(activePeerEmail).toLowerCase());
            if (sess) sess.lastActivityTs = lastPeerActivityTs;
          }
          return;
        }

        if (data.kind === "hangup") {
          peerInitiatedClose = true;
          const peerLabel = getDisplayName(activePeerEmail);
          await terminateAllConnections(false, true);
          addSystemMessage(`${peerLabel} ended the connection.`);
          return;
        }

        // In-band encrypted call/video/renegotiation controls (serialized into signalQueue)
        const INBAND_CALL_KINDS = new Set([
          "call-request",
          "call-response",
          "request-timeout",
          "video-request",
          "video-response",
          "video-off",
          "call-end",
          "media-offer",
          "media-answer"
        ]);
        if (INBAND_CALL_KINDS.has(data.kind)) {
          const sigMsg = { ...data, type: data.kind === "media-offer" ? "offer" : data.kind === "media-answer" ? "answer" : data.kind, viaDc: true };
          if (!sigMsg.from) sigMsg.from = activePeerEmail;
          signalQueue = signalQueue
            .then(() => {
              if (dataChannel !== localDc || dcEpoch !== myDcEpoch) return;
              return handleSignal(sigMsg);
            })
            .catch((err) => {
              ErrorLogger.capture("CALL", `In-band call signal failed (${data.kind})`, err);
              addSystemMessage(`Call signal error (${data.kind}): ${err?.name || "Error"}`);
            });
          return;
        }

        if (data.kind === "chat") {
          $("typingIndicator").classList.add("hidden");
          addChatMessage({ id: data.id, sender: data.sender, text: data.text, isMe: false });
          recordTranscriptMessage({
            id: data.id,
            sender: getDisplayName(data.sender),
            isMe: false,
            text: data.text,
            ts: formatDateTime(new Date())
          });
          // State 2: confirm message was received & decrypted
          sendMessageReceipt("received", [data.id]);
          if (data.isGroupTest) {
            sendSignal({
              type: "group-hello-ack",
              to: data.sender,
              from: currentUser?.email,
              msgId: data.id,
              groupId: data.groupId || null,
              ts: Date.now()
            });
          }
          // State 3: queue for read receipt and flush immediately if visible, focused & in view
          pendingUnreadPeerIds.add(data.id);
          requestAnimationFrame(() => flushPendingReadReceipts());
        } else if (data.kind === "receipt") {
          const ids = Array.isArray(data.ids) ? data.ids : [];
          if (data.status === "received" || data.status === "read") {
            ids.forEach((msgId) => updateMessageStatus(msgId, data.status));
          }
        } else if (data.kind === "typing") {
          $("typingUser").textContent = `${getDisplayName(data.sender)} is typing`;
          $("typingIndicator").classList.remove("hidden");
          clearTimeout(remoteTypingTimer);
          remoteTypingTimer = setTimeout(() => $("typingIndicator").classList.add("hidden"), 2500);
        } else if (data.kind === "edit") {
          const ok = applyMessageEdit(data.id, data.text, data.editedAt || null, false);
          if (ok && dataChannel === localDc && localDc.readyState === "open") {
            try {
              const ackPayload = JSON.stringify({ kind: "edit-ack", id: data.id, editedAt: data.editedAt || null });
              localDc.send(await CryptoLayer.encryptText(ackPayload, dcPeerEmail || activePeerEmail));
            } catch {}
          }
        } else if (data.kind === "edit-ack") {
          markLocalEditSynced(data.id, data.editedAt || null);
        } else if (data.kind === "recall") {
          applyMessageRecall(data.id);
        } else if (data.kind === "snippet") {
          renderSnippetCard({
            id: data.id,
            snippetKind: data.snippetKind || "audio",
            sender: data.sender || activePeerEmail,
            mime: data.mime,
            b64: data.b64,
            isMe: false
          });
        } else if (data.kind === "snippet-chunk") {
          if (!window.__scIncomingSnippets) window.__scIncomingSnippets = new Map();
          const map = window.__scIncomingSnippets;
          let rec = map.get(data.id);
          if (!rec) {
            rec = {
              id: data.id,
              snippetKind: data.snippetKind || "audio",
              sender: data.sender || activePeerEmail,
              mime: data.mime,
              total: Number(data.total) || 1,
              parts: new Array(Number(data.total) || 1),
              received: 0
            };
            map.set(data.id, rec);
          }
          if (typeof data.idx === "number" && rec.parts[data.idx] === undefined) {
            rec.parts[data.idx] = data.data || "";
            rec.received++;
          }
          if (rec.received >= rec.total) {
            map.delete(data.id);
            renderSnippetCard({
              id: rec.id,
              snippetKind: rec.snippetKind,
              sender: rec.sender,
              mime: rec.mime,
              b64: rec.parts.join(""),
              isMe: false
            });
          }
        } else if (data.kind === "passcode-msg") {
          renderSealedEnvelopeCard({
            id: data.id,
            sender: data.sender || activePeerEmail,
            passHash: data.passHash,
            payload: { kind: "chat", text: data.text }
          });
        } else if (data.kind === "passcode-media") {
          renderSealedEnvelopeCard({
            id: data.id,
            sender: data.sender || activePeerEmail,
            passHash: data.passHash,
            payload: {
              kind: "relay",
              from: data.sender || activePeerEmail,
              text: "",
              audioB64: data.snippetKind === "audio" ? data.b64 : null,
              audioMime: data.mime,
              attachment: data.snippetKind === "file" ? data.attachment : null
            }
          });
        } else if (data.kind === "file-offer") {
          await handleIncomingFileOffer(data);
        } else if (data.kind === "file-accept") {
          const gApproval = pendingGroupFileApprovals.get(data.batchId);
          if (gApproval) {
            const accPeer = String(data.from || activePeerEmail || "").toLowerCase();
            if (accPeer) gApproval.accepted.add(accPeer);
            addSystemMessage(`File approved by ${getDisplayName(accPeer || "peer")} (${gApproval.accepted.size}/${gApproval.members.size} accepted).`);
            if (gApproval.accepted.size + gApproval.declined.size >= gApproval.members.size) {
              clearTimeout(gApproval.timer);
              pendingGroupFileApprovals.delete(data.batchId);
              gApproval.resolve(Array.from(gApproval.accepted));
            }
          }
          const outB = outgoingBatches.get(data.batchId);
          const expectedCipher = outB?.cipher || CryptoLayer.getFileCipher();
          const rxCipher = data.cipher || "";
          const rxSigOk = data.cipherAttest
            ? await CryptoLayer.verifyCipherAttestation(data.batchId, rxCipher, data.cipherAttest.sigB64)
            : false;
          if (outB && rxCipher === expectedCipher && rxSigOk) {
            outB.cipherVerified = true;
            await CryptoLayer.setFileCipher(expectedCipher);
            syncCipherSelectUI(expectedCipher);
            const finalAttest = await CryptoLayer.createCipherAttestation(data.batchId, expectedCipher);
            await sendEncryptedControl({
              kind: "file-cipher-verified",
              batchId: data.batchId,
              cipher: expectedCipher,
              cipherAttest: finalAttest
            }).catch(() => {});
            addSystemMessage("send/receive cipher verified");
            sendAcceptedOutgoingBatch(data.batchId).catch((err) => {
              ErrorLogger.capture("FILE", "Outgoing batch rejected", err);
            });
          } else {
            if (outB) {
              outB.cancelled = true;
              outB.ui.actionsEl.innerHTML = "";
              outB.ui.statusEl.textContent = `Blocked: cipher mismatch or invalid signature (sender=${expectedCipher}, receiver=${rxCipher || "none"})`;
              outgoingBatches.delete(data.batchId);
            }
            await sendEncryptedControl({
              kind: "file-cipher-mismatch",
              batchId: data.batchId,
              senderCipher: expectedCipher,
              receiverCipher: rxCipher
            }).catch(() => {});
            addSystemMessage(`Transfer blocked: cipher mismatch (sender=${expectedCipher}, receiver=${rxCipher || "none"}).`);
          }
        } else if (data.kind === "file-cipher-verified") {
          const inB = incomingBatches.get(data.batchId);
          const sigOk = data.cipherAttest
            ? await CryptoLayer.verifyCipherAttestation(data.batchId, data.cipher, data.cipherAttest.sigB64)
            : false;
          if (inB && data.cipher === inB.offeredCipher && sigOk) {
            inB.verifiedCipher = data.cipher;
            inB.activeCipher = data.cipher;
            await CryptoLayer.setFileCipher(data.cipher);
            syncCipherSelectUI(data.cipher);
            inB.ui.statusEl.textContent = "send/receive cipher verified — receiving...";
            updateFileCardStats(inB.ui, {
              speedLabel: "↓",
              bytesPerSec: 0,
              remainingBytes: Math.max(0, (inB.totalSize || 0) - (inB.totalReceived || 0)),
              transferredBytes: inB.totalReceived || 0,
              totalBytes: inB.totalSize || 0,
              cipher: inB.activeCipher,
              route: inB.routeLabel || "Direct P2P"
            });
            addSystemMessage("send/receive cipher verified");
          } else if (inB) {
            inB.ui.actionsEl.innerHTML = "";
            inB.ui.statusEl.textContent = "Blocked: cipher verification failed";
            incomingBatches.delete(data.batchId);
          }
        } else if (data.kind === "file-cipher-mismatch") {
          const inB = incomingBatches.get(data.batchId);
          if (inB) {
            inB.ui.actionsEl.innerHTML = "";
            inB.ui.statusEl.textContent = `Blocked: cipher mismatch (${data.senderCipher} vs ${data.receiverCipher})`;
            incomingBatches.delete(data.batchId);
          }
          addSystemMessage(`Transfer blocked: cipher mismatch (${data.senderCipher} vs ${data.receiverCipher}).`);
        } else if (data.kind === "file-decline") {
          const b = outgoingBatches.get(data.batchId);
          if (b) {
            b.ui.actionsEl.innerHTML = "";
            b.ui.statusEl.textContent = "Declined by peer";
            outgoingBatches.delete(data.batchId);
          }
        } else if (data.kind === "file-cipher-switch" || data.kind === "cipher-handshake") {
          if (data.cipher) {
            const nonce = data.nonce || null;
            if (nonce && processedHandshakeNonces.has(nonce)) {
              return;
            }
            if (nonce) processedHandshakeNonces.add(nonce);
            const incomingEpoch = typeof data.epoch === "number" ? data.epoch : 0;
            const target = normalizeSessionCipherValue(data.cipher);
            // If we already sent a higher-epoch handshake and haven't converged yet, adopt the lexicographically higher/negotiated cipher once
            const curCipher = getActiveSelectedCipher();
            const chosenCipher = (data.kind === "cipher-handshake" && incomingEpoch < cipherEpoch && !cipherHandshakeDone)
              ? curCipher
              : target;
            cipherEpoch = Math.max(cipherEpoch, incomingEpoch);
            const activeCipher = await CryptoLayer.setFileCipher(chosenCipher);
            const sel = $("cipherSelect");
            if (sel) sel.value = activeCipher;
            syncCipherSelectUI(activeCipher);
            await sendEncryptedControl({
              kind: "cipher-handshake-ack",
              cipher: activeCipher,
              epoch: cipherEpoch,
              nonce
            }).catch(() => {});
            setPqcRekeying(false);
            if (!cipherHandshakeDone || activeCipher !== curCipher) {
              cipherHandshakeDone = true;
              addSystemMessage(`Cipher handshake verified: both peers on ${activeCipher}`);
            }
          }
        } else if (data.kind === "cipher-handshake-ack") {
          const ackCipher = normalizeSessionCipherValue(data.cipher);
          const curCipher = getActiveSelectedCipher();
          const ackEpoch = typeof data.epoch === "number" ? data.epoch : 0;
          if (ackCipher === curCipher) {
            cipherHandshakeDone = true;
            setPqcRekeying(false);
            syncCipherSelectUI(curCipher);
            addSystemMessage(`Cipher handshake verified: both peers on ${curCipher}`);
          } else if (ackEpoch > cipherEpoch) {
            cipherEpoch = ackEpoch;
            const activeCipher = await CryptoLayer.setFileCipher(ackCipher);
            const sel = $("cipherSelect");
            if (sel) sel.value = activeCipher;
            syncCipherSelectUI(activeCipher);
            cipherHandshakeDone = true;
            setPqcRekeying(false);
            addSystemMessage(`Cipher synchronized to peer: ${activeCipher}`);
          } else if (!cipherHandshakeDone) {
            cipherHandshakeDone = true;
            const nonce = `${myDeviceId}-${++cipherEpoch}-converge`;
            await sendEncryptedControl({ kind: "cipher-handshake", cipher: curCipher, epoch: cipherEpoch, nonce }).catch(() => {});
          }
        } else if (data.kind === "cipher-probe-init" || data.kind === "cipher-probe-result") {
          await CryptoLayer.setFileCipher("ML-KEM-1024+AES-GCM-256");
          syncCipherSelectUI("ML-KEM-1024+AES-GCM-256");
        } else if (data.kind === "file-cipher-offer") {
          setPqcRekeying(true, "negotiating");
          const myScores = await CryptoLayer.benchmarkFileCiphers();
          let bestCipher = "AES-GCM-256";
          let bestScore = -1;
          for (const [name, score] of Object.entries(myScores)) {
            const peerScore = data.scores?.[name];
            if (typeof peerScore === "number") {
              const combined = Math.min(score, peerScore);
              if (combined > bestScore) { bestScore = combined; bestCipher = name; }
            }
          }
          await CryptoLayer.setFileCipher(bestCipher);
          await sendEncryptedControl({ kind: "file-cipher-answer", cipher: bestCipher }).catch(() => {});
          setPqcRekeying(false);
          syncCipherSelectUI(CryptoLayer.getFileCipher ? CryptoLayer.getFileCipher() : null);
          addSystemMessage(`File encryption negotiated: ${bestCipher}`);
        } else if (data.kind === "file-cipher-answer") {
          if (data.cipher) {
            const activeCipher = await CryptoLayer.setFileCipher(data.cipher);
            setPqcRekeying(false);
            const sel = $("cipherSelect");
            if (sel) sel.value = activeCipher;
            syncCipherSelectUI(activeCipher);
            for (const [, b] of incomingBatches.entries()) {
              b.activeCipher = activeCipher;
              b.verifiedCipher = activeCipher;
              if (b.ui) {
                updateFileCardStats(b.ui, {
                  speedLabel: "↓",
                  bytesPerSec: 0,
                  remainingBytes: Math.max(0, (b.totalSize || 0) - (b.totalReceived || 0)),
                  transferredBytes: b.totalReceived || 0,
                  totalBytes: b.totalSize || 0,
                  cipher: activeCipher,
                  route: b.routeLabel || "Direct P2P"
                });
              }
            }
            addSystemMessage(`File encryption switched to: ${activeCipher}`);
          }
          if (typeof window.__scCipherAckResolver === "function") {
            window.__scCipherAckResolver(data.cipher);
          }
        } else if (data.kind === "file-pause") {
          const outB = outgoingBatches.get(data.batchId);
          if (outB) {
            outB.paused = true;
            outB.lastSampleBytes = outB.sentBytes || 0;
            outB.lastSampleTs = Date.now();
            setPauseButtonState(outB.ui, true);
            updateFileCardStats(outB.ui, { speedLabel: "↑", bytesPerSec: 0, remainingBytes: Math.max(0, outB.totalSize - (outB.sentBytes || 0)), cipher: CryptoLayer.getFileCipher(), route: outB.routeLabel });
            outB.ui.statusEl.textContent = "Paused by peer";
          }
          const inB = incomingBatches.get(data.batchId);
          if (inB) {
            inB.paused = true;
            inB.lastSampleBytes = inB.totalReceived || 0;
            inB.lastSampleTs = Date.now();
            setPauseButtonState(inB.ui, true);
            updateFileCardStats(inB.ui, { speedLabel: "↓", bytesPerSec: 0, remainingBytes: Math.max(0, inB.totalSize - (inB.totalReceived || 0)), cipher: inB.activeCipher || CryptoLayer.getFileCipher(), route: inB.routeLabel });
            inB.ui.statusEl.textContent = "Paused by sender";
          }
        } else if (data.kind === "file-resume-request") {
          const who = getDisplayName(data.from || activePeerEmail);
          const approved = confirm(`${who} requested to resume an interrupted/paused file transfer. Approve resume?`);
          await sendEncryptedControl({ kind: "file-resume-response", batchId: data.batchId, accepted: approved }).catch(() => {});
          if (approved) {
            const outB = outgoingBatches.get(data.batchId);
            if (outB) {
              outB.paused = false;
              outB.lastSampleBytes = outB.sentBytes || 0;
              outB.lastSampleTs = Date.now();
              setPauseButtonState(outB.ui, false);
              outB.ui.statusEl.textContent = "Resuming upload...";
            }
            const inB = incomingBatches.get(data.batchId);
            if (inB) {
              inB.paused = false;
              inB.lastSampleBytes = inB.totalReceived || 0;
              inB.lastSampleTs = Date.now();
              setPauseButtonState(inB.ui, false);
              inB.ui.statusEl.textContent = "Resuming download...";
            }
          }
        } else if (data.kind === "file-resume-response") {
          const outB = outgoingBatches.get(data.batchId);
          if (outB) {
            if (data.accepted) {
              outB.paused = false;
              outB.lastSampleBytes = outB.sentBytes || 0;
              outB.lastSampleTs = Date.now();
              setPauseButtonState(outB.ui, false);
              outB.ui.statusEl.textContent = "Resume approved — continuing upload...";
            } else {
              outB.cancelled = true;
              outB.paused = false;
              outB.ui.actionsEl.innerHTML = "";
              outB.ui.statusEl.textContent = "Cancelled (resume declined by peer)";
              const rNames = Array.from(outB.files.values()).map(f => f.name).join(", ");
              addSystemMessage(`Transfer of file "${rNames}" cancelled at ${formatDateTime(new Date())} (resume declined).`);
              await sendEncryptedControl({ kind: "file-cancel", batchId: data.batchId }).catch(() => {});
              outgoingBatches.delete(data.batchId);
            }
          }
          const inB = incomingBatches.get(data.batchId);
          if (inB) {
            if (data.accepted) {
              inB.paused = false;
              inB.lastSampleBytes = inB.totalReceived || 0;
              inB.lastSampleTs = Date.now();
              setPauseButtonState(inB.ui, false);
              inB.ui.statusEl.textContent = "Resume approved — continuing download...";
            } else {
              inB.ui.actionsEl.innerHTML = "";
              inB.ui.statusEl.textContent = "Cancelled (resume declined by sender)";
              const rNames = Array.from(inB.files.values()).map(f => f.name).join(", ");
              addSystemMessage(`Transfer of file "${rNames}" cancelled at ${formatDateTime(new Date())} (resume declined).`);
              await sendEncryptedControl({ kind: "file-cancel", batchId: data.batchId }).catch(() => {});
              for (const [, st] of inB.files.entries()) {
                if (st.writable) { try { await st.writable.abort(); } catch {} }
                st.chunks = [];
              }
              incomingBatches.delete(data.batchId);
            }
          }
        } else if (data.kind === "file-cancel") {
          const outB = outgoingBatches.get(data.batchId);
          if (outB) {
            outB.cancelled = true;
            outB.paused = false;
            if (outB.saveAckTimer) clearTimeout(outB.saveAckTimer);
            outB.ui.actionsEl.innerHTML = "";
            outB.ui.statusEl.textContent = "Cancelled by receiver";
            updateFileCardStats(outB.ui, { speedLabel: "↑", bytesPerSec: 0, remainingBytes: 0, cipher: CryptoLayer.getFileCipher(), route: outB.routeLabel });
            clearInterruptedTransferState(data.batchId);
            outgoingBatches.delete(data.batchId);
            addSystemMessage(`Receiver cancelled file transfer (${data.batchId.slice(0, 8)}) — transfer ended.`);
            showToast("Receiver cancelled the file transfer.");
          }
          const b = incomingBatches.get(data.batchId);
          if (b) {
            const names = Array.from(b.files.values()).map(f => f.name).join(", ") || "file";
            const dlIds = Array.from(b.files.values()).map(f => f.downloadId).filter(id => typeof id === "number");
            b.ui.actionsEl.innerHTML = "";
            b.ui.statusEl.textContent = "Cancelled by sender";
            updateFileCardStats(b.ui, { speedLabel: "↓", bytesPerSec: 0, remainingBytes: 0, cipher: b.activeCipher || CryptoLayer.getFileCipher(), route: b.routeLabel });
            for (const [, st] of b.files.entries()) {
              st.failedError = "Cancelled by sender";
              if (st.writable) { try { await st.writable.abort(); } catch {} }
              st.chunks = [];
            }
            clearInterruptedTransferState(data.batchId);
            incomingBatches.delete(data.batchId);
            addSystemMessage(`Sender cancelled transfer of "${names}".`);
            showToast(`Sender cancelled transfer of "${names}".`, 4500);
            if (confirm(`Sender cancelled the transfer of "${names}". Remove/delete the partial or downloaded file entry?`)) {
              for (const id of dlIds) {
                if (chrome.downloads && typeof chrome.downloads.removeFile === "function") {
                  chrome.downloads.removeFile(id, () => {});
                }
                if (chrome.downloads && typeof chrome.downloads.erase === "function") {
                  chrome.downloads.erase({ id }, () => {});
                }
              }
            }
          }
        } else if (data.kind === "file-complete") {
          await handleIncomingFileComplete(data);
        } else if (data.kind === "file-received") {
          const b = outgoingBatches.get(data.batchId);
          if (b) {
            const entry = b.files.get(data.fileId);
            if (entry) entry.receivedVerified = true;
            const allVerified = Array.from(b.files.values()).every(f => f.receivedVerified || f.savedConfirmed);
            if (allVerified) {
              if (b.saveAckTimer) clearTimeout(b.saveAckTimer);
              b.ui.actionsEl.innerHTML = "";
              b.ui.statusEl.textContent = "Received & verified by peer ✓";
              updateFileCardStats(b.ui, {
                speedLabel: "↑",
                bytesPerSec: 0,
                remainingBytes: 0,
                cipher: data.cipher || CryptoLayer.getFileCipher(),
                route: b.routeLabel
              });
              addSystemMessage(`Confirmed received & verified by peer (${data.cipher || CryptoLayer.getFileCipher()}).`);
              outgoingBatches.delete(data.batchId);
            } else {
              b.ui.statusEl.textContent = "File received & verified by peer...";
            }
          }
        } else if (data.kind === "file-saved") {
          const b = outgoingBatches.get(data.batchId);
          if (b) {
            const entry = b.files.get(data.fileId);
            if (entry) entry.savedConfirmed = Boolean(data.ok);
            const allDone = Array.from(b.files.values()).every(f => f.savedConfirmed);
            if (allDone) {
              if (b.saveAckTimer) clearTimeout(b.saveAckTimer);
              b.ui.actionsEl.innerHTML = "";
              b.ui.statusEl.textContent = "Saved by peer ✓";
              updateFileCardStats(b.ui, { speedLabel: "↑", bytesPerSec: 0, remainingBytes: 0, cipher: CryptoLayer.getFileCipher(), route: b.routeLabel });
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

// --- Call Media Helpers (Audio-Only Default, Safe Renegotiation, Keep Connection Alive on End Call) ---

function preferHighestQualityCodecs(targetPc) {
  if (!targetPc || typeof RTCRtpSender === "undefined" || typeof RTCRtpSender.getCapabilities !== "function") return;
  try {
    const audioCaps = RTCRtpSender.getCapabilities("audio");
    if (audioCaps && Array.isArray(audioCaps.codecs)) {
      const sortedAudio = [...audioCaps.codecs].sort((a, b) => {
        const rank = (c) => {
          const mime = String(c.mimeType || "").toLowerCase();
          if (mime.includes("opus")) return c.clockRate === 48000 ? 100 : 90;
          if (mime.includes("g722")) return 60;
          if (mime.includes("pcmu") || mime.includes("pcma")) return 20;
          return 10;
        };
        return rank(b) - rank(a);
      });
      targetPc.getTransceivers().forEach((tx) => {
        if (tx.receiver?.track?.kind === "audio" || tx.sender?.track?.kind === "audio") {
          if (typeof tx.setCodecPreferences === "function") {
            tx.setCodecPreferences(sortedAudio).catch(() => {});
          }
        }
      });
    }
    const videoCaps = RTCRtpSender.getCapabilities("video");
    if (videoCaps && Array.isArray(videoCaps.codecs)) {
      const sortedVideo = [...videoCaps.codecs].sort((a, b) => {
        const rank = (c) => {
          const mime = String(c.mimeType || "").toLowerCase();
          if (mime.includes("av1")) return 100;
          if (mime.includes("vp9")) return 90;
          if (mime.includes("h264")) return 80;
          if (mime.includes("vp8")) return 70;
          return 10;
        };
        return rank(b) - rank(a);
      });
      targetPc.getTransceivers().forEach((tx) => {
        if (tx.receiver?.track?.kind === "video" || tx.sender?.track?.kind === "video") {
          if (typeof tx.setCodecPreferences === "function") {
            tx.setCodecPreferences(sortedVideo).catch(() => {});
          }
        }
      });
    }
  } catch {}
}

function tuneSdpForHighQualityAudio(sdp) {
  if (!sdp || typeof sdp !== "string") return sdp;
  const rx = new RegExp("(a=fmtp:(\\d+)\\s+[^\r\n]*minptime=10[^\r\n]*)", "gi");
  return sdp.replace(
    rx,
    (m) => m.includes("stereo=1") ? m : `${m};stereo=1;sprop-stereo=1;maxaveragebitrate=128000;cbr=0;useinbandfec=1`
  );
}
async function probeVideoBandwidthProfile(targetPc) {
  let rttMs = null;
  let availableBitrateBps = null;
  if (targetPc && typeof targetPc.getStats === "function") {
    try {
      const stats = await targetPc.getStats();
      stats.forEach((rep) => {
        if (rep.type === "candidate-pair" && (rep.nominated || rep.state === "succeeded")) {
          if (typeof rep.currentRoundTripTime === "number") {
            rttMs = Math.round(rep.currentRoundTripTime * 1000);
          }
          if (typeof rep.availableOutgoingBitrate === "number") {
            availableBitrateBps = rep.availableOutgoingBitrate;
          }
        }
      });
    } catch {}
  }
  // Active RTT/ping probe fallback
  if (rttMs === null && dataChannel && dataChannel.readyState === "open" && CryptoLayer.isReady()) {
    const t0 = performance.now();
    try {
      await sendEncryptedControl({ kind: "ping", ts: Date.now(), probe: "video-bw" });
      rttMs = Math.max(1, Math.round(performance.now() - t0));
    } catch {}
  }
  const mbps = availableBitrateBps ? (availableBitrateBps / 1e6) : (rttMs && rttMs < 60 ? 5.0 : rttMs && rttMs < 150 ? 2.5 : 1.0);
  if (mbps >= 4.0 && (rttMs === null || rttMs < 120)) {
    return { width: 1920, height: 1080, frameRate: 30, maxBitrate: 4500000, label: "1080p30", rttMs, mbps };
  }
  if (mbps >= 2.0 && (rttMs === null || rttMs < 200)) {
    return { width: 1280, height: 720, frameRate: 30, maxBitrate: 2500000, label: "720p30", rttMs, mbps };
  }
  if (mbps >= 0.9) {
    return { width: 854, height: 480, frameRate: 24, maxBitrate: 1200000, label: "480p24", rttMs, mbps };
  }
  return { width: 640, height: 360, frameRate: 20, maxBitrate: 600000, label: "360p20", rttMs, mbps };
}


let callTelemetryTimer = null;
let prevTelemetrySample = null; // { ts, audioBytes, videoBytes }

function formatBitrate(bps) {
  if (!bps || bps <= 0) return "0 kbps";
  if (bps >= 1000000) return `${(bps / 1000000).toFixed(2)} Mbps`;
  return `${Math.round(bps / 1000)} kbps`;
}

function stopCallMediaTelemetry() {
  if (callTelemetryTimer) {
    clearInterval(callTelemetryTimer);
    callTelemetryTimer = null;
  }
  prevTelemetrySample = null;
  try {
    const strip = $("callMediaTelemetryStrip");
    const codecEl = $("callMediaTelemetryCodec");
    const brEl = $("callMediaTelemetryBitrate");
    if (codecEl) codecEl.textContent = "Codec: —";
    if (brEl) brEl.textContent = "Bitrate: —";
    if (strip) strip.classList.add("hidden");
  } catch {}
}

async function sampleCallMediaTelemetry() {
  const strip = $("callMediaTelemetryStrip");
  const codecEl = $("callMediaTelemetryCodec");
  const brEl = $("callMediaTelemetryBitrate");
  if (!inCall || !pc || pc.connectionState === "closed") {
    stopCallMediaTelemetry();
    return;
  }
  if (strip) strip.classList.remove("hidden");

  let audioCodec = null;
  let videoCodec = null;
  let audioBytes = 0;
  let videoBytes = 0;

  try {
    if (typeof pc.getStats === "function") {
      const stats = await pc.getStats();
      const codecs = new Map();
      stats.forEach((rep) => {
        if (rep.type === "codec") {
          codecs.set(rep.id, rep);
        }
      });
      stats.forEach((rep) => {
        if (rep.type === "outbound-rtp" || rep.type === "inbound-rtp") {
          const kind = rep.kind || rep.mediaType;
          const bytes = Number(rep.bytesSent ?? rep.bytesReceived ?? 0);
          const cObj = rep.codecId ? codecs.get(rep.codecId) : null;
          const mime = cObj?.mimeType ? String(cObj.mimeType).replace(/^(audio|video)\//i, "").toUpperCase() : null;
          if (kind === "audio") {
            audioBytes += bytes;
            if (mime && !audioCodec) audioCodec = mime;
          } else if (kind === "video" && (videoEnabled || remoteVideoActive)) {
            videoBytes += bytes;
            if (mime && !videoCodec) videoCodec = mime;
          }
        }
      });
    }
  } catch {}

  const now = Date.now();
  let bps = 0;
  if (prevTelemetrySample && now > prevTelemetrySample.ts) {
    const dtSec = (now - prevTelemetrySample.ts) / 1000;
    const dAudio = Math.max(0, audioBytes - prevTelemetrySample.audioBytes);
    const dVideo = (videoEnabled || remoteVideoActive) ? Math.max(0, videoBytes - prevTelemetrySample.videoBytes) : 0;
    bps = ((dAudio + dVideo) * 8) / dtSec;
  }
  prevTelemetrySample = { ts: now, audioBytes, videoBytes };

  const parts = [];
  if (audioCodec) parts.push(`Audio: ${audioCodec}`);
  else parts.push("Audio: OPUS");
  if (videoEnabled || remoteVideoActive) {
    parts.push(`Video: ${videoCodec || "VP9/AV1"}`);
  }
  if (codecEl) codecEl.textContent = `Codec: ${parts.join(" • ")}`;
  if (brEl) brEl.textContent = `Bitrate: ${formatBitrate(bps)}`;
}

function startCallMediaTelemetry() {
  stopCallMediaTelemetry();
  const strip = $("callMediaTelemetryStrip");
  if (strip) strip.classList.remove("hidden");
  sampleCallMediaTelemetry().catch(() => {});
  callTelemetryTimer = setInterval(() => {
    sampleCallMediaTelemetry().catch(() => {});
  }, 1000);
}

function clearAllVideoArtifacts() {
  if (localStream) {
    localStream.getVideoTracks().forEach((t) => {
      try { t.stop(); } catch {}
      localStream.removeTrack(t);
    });
  }
  if (pendingLocalVideoTrack) {
    try { pendingLocalVideoTrack.stop(); } catch {}
    pendingLocalVideoTrack = null;
  }
  if (pc && typeof pc.getSenders === "function") {
    pc.getSenders().forEach((sender) => {
      if (sender && sender.track && sender.track.kind === "video") {
        sender.replaceTrack(null).catch(() => {});
      }
    });
  }
  videoEnabled = false;
  remoteVideoActive = false;
  videoRequestPending = false;
  if ($("localVideo")) { $("localVideo").srcObject = null; $("localVideo").classList.add("hidden"); }
  if ($("remoteVideo")) { $("remoteVideo").srcObject = null; $("remoteVideo").classList.add("hidden"); }
  const grid = $("remoteMeshGrid");
  if (grid) {
    grid.querySelectorAll("video").forEach((v) => { v.srcObject = null; v.classList.add("hidden"); });
    grid.classList.add("hidden");
  }
  if ($("audioOnlyPlaceholder")) {
    $("audioOnlyPlaceholder").textContent = "Audio Call Active (Video Off)";
    $("audioOnlyPlaceholder").classList.remove("hidden");
  }
}

function sendCallControl(payload) {
  const dcReady = dataChannel && dataChannel.readyState === "open" && CryptoLayer.isReady();
  if (dcReady) {
    let kind = payload.type;
    if (kind === "offer") kind = "media-offer";
    else if (kind === "answer") kind = "media-answer";
    const obj = { ...payload, kind, from: payload.from || currentUser?.email };
    return CryptoLayer.encryptText(JSON.stringify(obj), payload?.to || activePeerEmail || null)
      .then((enc) => {
        if (dataChannel && dataChannel.readyState === "open") {
          dataChannel.send(enc);
          return true;
        }
        return sendSignal(payload);
      })
      .catch(() => sendSignal(payload));
  }
  return Promise.resolve(sendSignal(payload));
}

function syncCallButtonsUI() {
  const callBtn = $("callBtn");
  if (callBtn) {
    if (inCall) {
      callBtn.disabled = true;
      callBtn.classList.add("in-call");
      callBtn.innerHTML = "&#128222; In Call";
      callBtn.title = "Call is active — click End Call to return to chat & files";
    } else {
      callBtn.disabled = false;
      callBtn.classList.remove("in-call");
      callBtn.innerHTML = "&#128222; Call";
      callBtn.title = "Start encrypted Audio Call (add video after)";
    }
  }

  const openChs = typeof getOpenPeerChannels === "function" ? getOpenPeerChannels() : [];
  const peerVerified = Boolean(
    activeGroupCallId ||
    openChs.length > 0 ||
    (activePeerEmail && isPeerConnected(activePeerEmail)) ||
    (dataChannel && dataChannel.readyState === "open" && CryptoLayer.isReady())
  );
  const meshHasPeers = Boolean(typeof ConferenceMesh !== "undefined" && ConferenceMesh?.getRemotePeers && ConferenceMesh.getRemotePeers().length >= 1);
  const callEstablished = Boolean(inCall || peerVerified || meshHasPeers);
  if (callBtn && !inCall) {
    callBtn.disabled = !callEstablished;
  }
  const addTopBtn = $("addUserTopBtn");
  if (addTopBtn) {
    addTopBtn.disabled = !callEstablished;
  }
  const addCallBtn = $("addCallUserBtn");
  if (addCallBtn) {
    addCallBtn.disabled = !callEstablished;
  }

  const camBtn = $("camBtn");
  const videoOffBtn = $("videoOffBtn");
  if (camBtn) {
    if (videoEnabled) {
      camBtn.disabled = true;
      camBtn.textContent = "Video On";
      camBtn.title = "Video is active";
    } else if (videoRequestPending) {
      camBtn.disabled = true;
      camBtn.textContent = "Video Pending...";
      camBtn.title = "Waiting for peer to approve video";
    } else if (!hardwareState.hasCam) {
      camBtn.disabled = true;
      camBtn.textContent = "Request Video";
      camBtn.title = "No camera detected on this machine";
    } else {
      camBtn.disabled = !inCall;
      camBtn.textContent = "Request Video";
      camBtn.title = "Request to turn on video for both users";
    }
  }
  if (videoOffBtn) {
    videoOffBtn.classList.toggle("hidden", !videoEnabled);
  }
}

function stopAllLocalTracks() {
  if (pendingLocalAudioTrack) {
    try { pendingLocalAudioTrack.stop(); } catch {}
    pendingLocalAudioTrack = null;
  }
  if (pendingLocalVideoTrack) {
    try { pendingLocalVideoTrack.stop(); } catch {}
    pendingLocalVideoTrack = null;
  }
  if (localStream) {
    localStream.getTracks().forEach((t) => {
      try { t.stop(); } catch {}
    });
    localStream = null;
  }
}

function resetCallMediaAndUI(targetPc = pc) {
  stopAllLocalTracks();
  // Null out sender tracks so RTP stops immediately while keeping transceivers reusable & pc/DC alive
  if (targetPc && typeof targetPc.getSenders === "function") {
    try {
      targetPc.getSenders().forEach((sender) => {
        if (sender && sender.track) {
          sender.replaceTrack(null).catch(() => {});
        }
      });
    } catch {}
  }

  const remoteAudioEl = $("remoteAudio");
  const remoteVideoEl = $("remoteVideo");
  const localVideoEl = $("localVideo");
  if (remoteAudioEl) remoteAudioEl.srcObject = null;
  if (remoteVideoEl) {
    remoteVideoEl.srcObject = null;
    remoteVideoEl.classList.add("hidden");
  }
  if (localVideoEl) {
    localVideoEl.srcObject = null;
    localVideoEl.classList.add("hidden");
  }
  $("audioOnlyPlaceholder").textContent = "Audio Call Active (Video Off)";
  $("audioOnlyPlaceholder").classList.remove("hidden");
  $("videoStage").classList.add("hidden");

  if (pendingConsent && (pendingConsent.type === "audio" || pendingConsent.type === "video")) {
    pendingConsent = null;
    $("consentBanner").classList.add("hidden");
  }

  stopCallMediaTelemetry();
  inCall = false;
  isMuted = false;
  videoEnabled = false;
  videoRequestPending = false;
  remoteVideoActive = false;
  $("muteBtn").textContent = "Mute";
  syncCallButtonsUI();
}

async function endActiveCallMedia(notifyPeer = true) {
  if (!inCall && !localStream && !pendingLocalAudioTrack && !pendingLocalVideoTrack) {
    resetCallMediaAndUI(pc);
    return;
  }
  if (notifyPeer && activePeerEmail) {
    await sendCallControl({ type: "call-end", to: activePeerEmail, from: currentUser?.email });
  }
  resetCallMediaAndUI(pc);
  // Keep pc, dataChannel, CryptoLayer, heartbeat watchdog, activePeerEmail, banner, and file transfers LIVE!
  if (activePeerEmail && isPeerConnected(activePeerEmail)) {
    addSystemMessage("Call ended. Secure chat & file connection remains open.");
    showToast("Call ended — still connected for chat & files.");
    const input = $("msgInput");
    if (input) input.focus();
  } else {
    addSystemMessage("Call ended.");
  }
}

function findTransceiverByKind(targetPc, kind) {
  if (!targetPc || typeof targetPc.getTransceivers !== "function") return null;
  return (
    targetPc.getTransceivers().find(
      (t) => t.receiver?.track?.kind === kind || t.sender?.track?.kind === kind
    ) || null
  );
}

function addTrackToLocalStream(track) {
  if (!track) return;
  if (!localStream) localStream = new MediaStream();
  localStream.getTracks().forEach((existing) => {
    if (existing.kind === track.kind && existing !== track) {
      try { existing.stop(); } catch {}
      localStream.removeTrack(existing);
    }
  });
  localStream.addTrack(track);
}

async function attachOrReplaceTrack(targetPc, kind, track, isOfferer) {
  if (!targetPc || targetPc.signalingState === "closed") {
    return { sender: null, transceiver: null, needsNegotiation: false };
  }
  let tx = findTransceiverByKind(targetPc, kind);

  if (track) {
    addTrackToLocalStream(track);
    if (kind === "audio") track.enabled = !isMuted;
    if (tx) {
      await tx.sender.replaceTrack(track);
      const wasActive = tx.currentDirection === "sendrecv";
      if (tx.direction !== "sendrecv") tx.direction = "sendrecv";
      CryptoLayer.attachSenderTransform(tx.sender);
      return { sender: tx.sender, transceiver: tx, needsNegotiation: Boolean(isOfferer && !wasActive) };
    }
    const sender = targetPc.addTrack(track, localStream);
    CryptoLayer.attachSenderTransform(sender);
    tx = findTransceiverByKind(targetPc, kind);
    return { sender, transceiver: tx, needsNegotiation: Boolean(isOfferer) };
  }

  // Receive-only fallback when user has no mic or camera
  if (tx) {
    if (isOfferer && tx.direction === "inactive") {
      tx.direction = "recvonly";
      return { sender: tx.sender, transceiver: tx, needsNegotiation: true };
    }
    return { sender: tx.sender, transceiver: tx, needsNegotiation: false };
  }
  if (isOfferer && typeof targetPc.addTransceiver === "function") {
    tx = targetPc.addTransceiver(kind, { direction: "recvonly" });
    return { sender: tx.sender, transceiver: tx, needsNegotiation: true };
  }
  return { sender: null, transceiver: null, needsNegotiation: false };
}

async function acquireLocalMediaTrack(kind) {
  await detectHardware();
  if (kind === "audio" && !hardwareState.hasMic) {
    return { track: null, reason: "no-hardware" };
  }
  if (kind === "video" && !hardwareState.hasCam) {
    return { track: null, reason: "no-hardware" };
  }
  if (!navigator.mediaDevices || !navigator.mediaDevices.getUserMedia) {
    return { track: null, reason: "unsupported" };
  }
  try {
    const constraints = kind === "audio" ? { audio: true, video: false } : { video: true, audio: false };
    const stream = await navigator.mediaDevices.getUserMedia(constraints);
    const track = kind === "audio" ? stream.getAudioTracks()[0] : stream.getVideoTracks()[0];
    if (!track) return { track: null, reason: "no-track" };

    if (kind === "audio" && !permState.micAllowed) {
      permState.micAllowed = true;
      await Vault.setLocal("permState", permState);
      refreshPermModalUI();
    }
    if (kind === "video" && !permState.camAllowed) {
      permState.camAllowed = true;
      await Vault.setLocal("permState", permState);
      refreshPermModalUI();
    }
    return { track, reason: null };
  } catch (err) {
    ErrorLogger.warn("MEDIA", `Could not access ${kind}: ${err?.name || "Error"}`, err);
    return { track: null, reason: err?.name || "denied" };
  }
}

function showCallStageUI() {
  $("videoStage").classList.remove("hidden");
  if (inCall && !callTelemetryTimer) startCallMediaTelemetry();

  if (videoEnabled && localStream && localStream.getVideoTracks().length > 0) {
    $("localVideo").srcObject = localStream;
    $("localVideo").classList.remove("hidden");
  } else {
    $("localVideo").srcObject = null;
    $("localVideo").classList.add("hidden");
  }

  if (remoteVideoActive) {
    $("audioOnlyPlaceholder").classList.add("hidden");
    $("remoteVideo").classList.remove("hidden");
  } else if (videoEnabled) {
    $("audioOnlyPlaceholder").textContent = "Your video is on (peer camera off)";
    $("audioOnlyPlaceholder").classList.remove("hidden");
    $("remoteVideo").classList.add("hidden");
  } else {
    $("audioOnlyPlaceholder").textContent = "Audio Call Active (Video Off)";
    $("audioOnlyPlaceholder").classList.remove("hidden");
    $("remoteVideo").classList.add("hidden");
  }
  syncCallButtonsUI();
}

function syncRemoteMediaElements(targetPc = pc) {
  if (!targetPc || !inCall) return;
  const audioTracks = [];
  const videoTracks = [];
  targetPc.getReceivers().forEach((r) => {
    const t = r.track;
    if (!t || t.readyState === "ended") return;
    if (t.kind === "audio") audioTracks.push(t);
    else if (t.kind === "video") videoTracks.push(t);
  });

  const remoteAudioEl = $("remoteAudio");
  if (remoteAudioEl && audioTracks.length > 0) {
    remoteAudioEl.srcObject = new MediaStream(audioTracks);
    remoteAudioEl.play().catch(() => {});
  }

  const remoteVideoEl = $("remoteVideo");
  if (remoteVideoEl && videoTracks.length > 0 && (videoEnabled || remoteVideoActive)) {
    remoteVideoEl.muted = true; // Audio plays exclusively via #remoteAudio
    remoteVideoEl.srcObject = new MediaStream(videoTracks);
    remoteVideoEl.play().catch(() => {});
  }
  showCallStageUI();
}

async function sendMediaUpgradeOffer(localPc, peerEmail, mode) {
  if (!localPc || pc !== localPc || localPc.signalingState !== "stable") return;
  try {
    const offer = await localPc.createOffer();
    if (pc !== localPc || localPc.signalingState !== "stable") return;
    await localPc.setLocalDescription(offer);
    await sendCallControl({ type: "offer", to: peerEmail, from: currentUser.email, offer, mode });
  } catch (err) {
    ErrorLogger.capture("CALL", `Media upgrade offer (${mode}) failed`, err);
    addSystemMessage(`Call upgrade failed (${mode}): ${err?.name || "Error"}`);
  }
}

// --- Connection & Call Requests ---
async function requestPqcConnection() {
  const peerEmail = $("peerEmailInput").value.trim();
  if (!peerEmail) return addSystemMessage("Enter or select a contact's email address first.");
  const matchedGroup = savedGroups.find(
    g => (g.name && g.name.toLowerCase() === peerEmail.toLowerCase()) || (g.id === activeGroupId && !peerEmail.includes("@"))
  );
  if (matchedGroup) {
    activeGroupId = matchedGroup.id;
    await connectActiveGroupMesh();
    return;
  }
  if (!ws || ws.readyState !== WebSocket.OPEN) {
    ErrorLogger.warn("SIGNAL", `Connect clicked while signaling offline (state=${ws ? ws.readyState : "null"})`);
    addSystemMessage("Signaling server offline — reconnecting now. Try Connect again once the dot turns green.");
    showToast("Signaling reconnecting — please retry in a moment.");
    connectSignaling();
    return;
  }
  if (pc && (pc.connectionState === "failed" || pc.connectionState === "closed" || pc.signalingState === "closed" || (dataChannel && dataChannel.readyState === "closed"))) {
    await terminateAllConnections(false, true);
  }
  addSystemMessage(`Checking if ${getDisplayName(peerEmail)} is online...`);
  const online = await checkPeerOnline(peerEmail);
  if (!online) {
    addSystemMessage(`${getDisplayName(peerEmail)} is not connected right now.`);
    showToast(`${getDisplayName(peerEmail)} is not connected — leave a Relay message.`);
    openRelayComposerModal(peerEmail);
    return;
  }
  activePeerEmail = peerEmail;
  const sentAt = new Date().toISOString();
  const initCipher = getActiveSelectedCipher();
  originatorCipher = initCipher;
  const sent = sendSignal({ type: "connect-request", to: peerEmail, from: currentUser.email, fromDeviceId: myDeviceId, fromDeviceLabel: myDeviceLabel, targetDeviceId: activePeerDeviceId || null, cipher: initCipher });
  ErrorLogger.logAction("SIGNAL", "connect_request_sent", { to: peerEmail, targetDeviceId: activePeerDeviceId });
  if (sent) {
    startOutgoingRequestTimer(peerEmail, "connect", sentAt, false);
    addSystemMessage(`${getDisplayName(peerEmail)} is connected — waiting up to 30s for them to accept...`);
    showToast(`${getDisplayName(peerEmail)} is online — waiting to accept (30s).`);
  } else {
    addSystemMessage("Could not send connection request — signaling disconnected.");
  }
}

async function openPqcTextOffer(peerEmail) {
  isCallOriginator = true;
  let pqcInit;
  try {
    pqcInit = await CryptoLayer.createHandshakeInit(peerEmail);
  } catch (err) {
    const msg = err?.message || "ML-KEM-768 bundle unavailable";
    ErrorLogger.capture("CRYPTO", "Blocked non-PQ handshake offer", err);
    addSystemMessage(`Handshake blocked (${getDisplayName(peerEmail)}): ${msg}`);
    showToast("ML-KEM-768 bundle missing — cannot start PQ connection.", 4000);
    return;
  }
  if (!pqcInit || pqcInit.alg !== "ML-KEM-768") {
    ErrorLogger.capture("CRYPTO", "Rejected non-PQ offer attempt", { peerEmail, alg: pqcInit?.alg || null });
    addSystemMessage(`Blocked non-PQ offer to ${getDisplayName(peerEmail)} (ML-KEM-768 required).`);
    return;
  }

  const localPc = createPeerConnection(peerEmail);
  setupDataChannel(localPc.createDataChannel("chat"), "Chat", peerEmail);

  try {
    const handshakeId = `${pcEpoch}-${Date.now().toString(36)}`;
    if (pc !== localPc || localPc.signalingState === "closed") return;
    const offer = await localPc.createOffer();
    if (pc !== localPc || localPc.signalingState !== "stable") return;
    await localPc.setLocalDescription(offer);
    sendSignal({ type: "offer", to: peerEmail, from: currentUser.email, offer, mode: "text", pqcInit, handshakeId });
  } catch (err) {
    console.warn("Secure Comm: openPqcTextOffer failed:", localPc.signalingState, err?.name, err?.message);
    addSystemMessage(`Connection offer failed: ${err?.name || "Error"}`);
  }
}

async function requestAudioCall() {
  const peerEmail = $("peerEmailInput").value.trim();
  if (!peerEmail) return addSystemMessage("Enter or select a contact's email address first.");
  if (inCall) {
    showToast("A call is already active.");
    return;
  }
  const hasActiveP2p = Boolean(isPeerConnected(peerEmail));
  if (activePeerEmail && activePeerEmail.toLowerCase() !== peerEmail.toLowerCase() && isPeerConnected(activePeerEmail)) {
    showToast(`Already connected to ${getDisplayName(activePeerEmail)}. Click Disconnect first.`);
    return;
  }
  if (!hasActiveP2p && (!ws || ws.readyState !== WebSocket.OPEN)) {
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
  const micPermOk = await isMediaPermissionEnabled("audio");
  if (!micPermOk) {
    openMediaPermPrompt("audio", () => requestAudioCall());
    return;
  }

  if (hasActiveP2p) {
    activePeerEmail = peerEmail;
    const sentAt = new Date().toISOString();
    startOutgoingRequestTimer(peerEmail, "call", sentAt, true);
    addSystemMessage(`${getDisplayName(peerEmail)} is connected — waiting up to 30s for them to accept the call...`);
    showToast(`${getDisplayName(peerEmail)} is connected — waiting to accept call (30s).`);
    const callCipher = getActiveSelectedCipher();
    originatorCipher = callCipher;
    await sendCallControl({
      type: "call-request",
      to: peerEmail,
      from: currentUser.email,
      hasActiveP2p: true,
      cipher: callCipher,
      sentAt
    });
    return;
  }

  addSystemMessage(`Checking if ${getDisplayName(peerEmail)} is online...`);
  const online = await checkPeerOnline(peerEmail);
  if (online) {
    activePeerEmail = peerEmail;
    const sentAt = new Date().toISOString();
    startOutgoingRequestTimer(peerEmail, "call", sentAt, false);
    addSystemMessage(`${getDisplayName(peerEmail)} is connected — waiting up to 30s for them to accept the call...`);
    showToast(`${getDisplayName(peerEmail)} is connected — waiting to accept call (30s).`);
    const callCipher = getActiveSelectedCipher();
    originatorCipher = callCipher;
    await sendCallControl({
      type: "call-request",
      to: peerEmail,
      from: currentUser.email,
      hasActiveP2p: false,
      cipher: callCipher,
      sentAt
    });
  } else {
    addSystemMessage(`${getDisplayName(peerEmail)} is not connected right now.`);
    showToast(`${getDisplayName(peerEmail)} is not connected — leave a Text or Voice Relay message.`);
    openRelayComposerModal(peerEmail);
  }
}

async function startAudioOffer(peerEmail, peerNeedsAudioNegotiation = true) {
  isCallOriginator = true;
  const alreadyConnected = Boolean(isPeerConnected(peerEmail));
  if (alreadyConnected && pc && pc.signalingState !== "closed") {
    // Upgrade or re-initiate Audio on the EXISTING secure connection (zero chat/file teardown!)
    const localPc = pc;
    const { track, reason } = await acquireLocalMediaTrack("audio");
    if (!track && reason) {
      addSystemMessage(`Mic unavailable (${reason}) — joining audio receive-only.`);
    }
    inCall = true;
    isMuted = false;
    videoEnabled = false;
    remoteVideoActive = false;
    videoRequestPending = false;
    $("muteBtn").textContent = "Mute";
    await upgradeActiveSessionMode("Audio Call");

    const { needsNegotiation } = await attachOrReplaceTrack(localPc, "audio", track, true);
    showCallStageUI();
    syncRemoteMediaElements(localPc);
    if (needsNegotiation || peerNeedsAudioNegotiation) {
      await sendMediaUpgradeOffer(localPc, peerEmail, "audio-upgrade");
    } else {
      addSystemMessage(`Audio call resumed with ${getDisplayName(peerEmail)}.`);
    }
    return;
  }

  // Fresh connection + Audio-Only call (never requests video transceiver upfront!)
  const localPc = createPeerConnection(peerEmail);
  setupDataChannel(localPc.createDataChannel("chat"), "Audio Call", peerEmail);
  if (!activeSessionId) {
    await startHistorySession(peerEmail, "Audio Call");
  } else {
    await upgradeActiveSessionMode("Audio Call");
  }
  if (pc !== localPc || localPc.signalingState === "closed") return;

  inCall = true;
  isMuted = false;
  videoEnabled = false;
  remoteVideoActive = false;
  videoRequestPending = false;
  $("muteBtn").textContent = "Mute";

  const { track, reason } = await acquireLocalMediaTrack("audio");
  if (pc !== localPc || localPc.signalingState === "closed") {
    if (track) track.stop();
    return;
  }
  if (track) {
    await attachOrReplaceTrack(localPc, "audio", track, true);
  } else {
    addSystemMessage(`Mic unavailable (${reason || "off"}) — joining audio receive-only.`);
  }
  showCallStageUI();

  try {
    const pqcInit = await CryptoLayer.createHandshakeInit();
    if (pc !== localPc || localPc.signalingState === "closed") return;
    preferHighestQualityCodecs(localPc);
    const rawOffer = await localPc.createOffer({ offerToReceiveAudio: true, offerToReceiveVideo: false });
    const offer = { type: rawOffer.type, sdp: tuneSdpForHighQualityAudio(rawOffer.sdp) };
    if (pc !== localPc || localPc.signalingState !== "stable") return;
    await localPc.setLocalDescription(offer);
    sendSignal({ type: "offer", to: peerEmail, from: currentUser.email, offer, mode: "audio", pqcInit });
  } catch (err) {
    console.warn("Secure Comm: startAudioOffer failed:", localPc.signalingState, err?.name, err?.message);
    addSystemMessage(`Audio call offer failed: ${err?.name || "Error"}`);
  }
}

async function startVideoUpgradeAsOfferer(peerHasCam = true, peerNeedsVideoNegotiation = true) {
  const localPc = pc;
  if (!localPc || localPc.signalingState === "closed" || !inCall) return;

  const bwProfile = await probeVideoBandwidthProfile(localPc);
  addSystemMessage(`Video bandwidth test: ${bwProfile.label} (est. ${bwProfile.mbps.toFixed(1)} Mbps${bwProfile.rttMs !== null ? `, RTT ${bwProfile.rttMs}ms` : ""}).`);
  const { track, reason } = await acquireLocalMediaTrack("video");
  if (pc !== localPc || localPc.signalingState === "closed" || !inCall) {
    if (track) track.stop();
    return;
  }
  if (track && typeof track.applyConstraints === "function") {
    track.applyConstraints({
      width: { ideal: bwProfile.width },
      height: { ideal: bwProfile.height },
      frameRate: { ideal: bwProfile.frameRate }
    }).catch(() => {});
  }
  if (!track) {
    addSystemMessage(`Local camera unavailable (${reason || "off"}) — viewing peer video only.`);
  }

  videoRequestPending = false;
  videoEnabled = Boolean(track);
  remoteVideoActive = Boolean(peerHasCam);
  await upgradeActiveSessionMode("Video Call");

  const { needsNegotiation } = await attachOrReplaceTrack(localPc, "video", track, true);
  const vTx = findTransceiverByKind(localPc, "video");
  if (vTx?.sender && typeof vTx.sender.getParameters === "function" && typeof vTx.sender.setParameters === "function") {
    try {
      const params = vTx.sender.getParameters();
      if (params.encodings && params.encodings[0]) {
        params.encodings[0].maxBitrate = bwProfile.maxBitrate;
        await vTx.sender.setParameters(params);
      }
    } catch {}
  }
  preferHighestQualityCodecs(localPc);
  showCallStageUI();
  syncRemoteMediaElements(localPc);
  if (needsNegotiation || peerNeedsVideoNegotiation) {
    await sendMediaUpgradeOffer(localPc, activePeerEmail, "video-upgrade");
  } else {
    addSystemMessage(`Video call resumed with ${getDisplayName(activePeerEmail)}.`);
  }
}

// --- Consent Prompts ---
function showConsentPrompt(type, from, extra = {}) {
  clearIncomingConsentTimer();
  const sentAt = extra.sentAt || new Date().toISOString();
  pendingConsent = { type, from, ...extra, sentAt };
  const label = getDisplayName(from);
  if (type === "connect") {
    $("consentText").textContent = `${label} is trying to connect with you via Secure Post Quantum Encryption connection.`;
  } else if (type === "audio") {
    $("consentText").textContent = `${label} wants to start an Audio Call.`;
  } else if (type === "video") {
    $("consentText").textContent = `${label} wants to turn on Video for both users.`;
  } else if (type === "relay") {
    const kindLabel = extra.relayKind === "voice"
      ? `Voice Relay (${formatDuration(extra.durationSec || 0)})`
      : "Text Relay";
    const tsLabel = extra.createdAt ? formatDateTime(new Date(extra.createdAt)) : "";
    $("consentText").textContent =
      `[${extra.relayId}] ${kindLabel} from ${label}${tsLabel ? ` (created ${tsLabel})` : ""}. Accept this Relay message?`;
  }
  $("consentBanner").classList.remove("hidden");

  // Auto-expire connect/audio Allow/Deny prompt after 30 seconds and log missed call
  if (type === "connect" || type === "audio") {
    incomingConsentTimer = setTimeout(() => {
      incomingConsentTimer = null;
      if (pendingConsent && pendingConsent.type === type && pendingConsent.from === from) {
        dismissMissedIncomingConsent(from, type === "audio" ? "call" : "connect", sentAt);
      }
    }, REQUEST_TIMEOUT_MS);
  }
}

$("consentAllowBtn").addEventListener("click", async () => {
  if (!pendingConsent) return;
  clearIncomingConsentTimer();
  const pendingConsentSaved = pendingConsent;
  const { type, from, hasActiveP2p } = pendingConsent;
  pendingConsent = null;
  $("consentBanner").classList.add("hidden");

  if (type === "connect") {
    if (pendingConsentSaved.cipher) {
      await syncToOriginatorCipher(pendingConsentSaved.cipher, "originator");
    }
    const prevPeer = activePeerEmail && activePeerEmail.toLowerCase() !== String(from || "").toLowerCase() ? activePeerEmail : null;
    if (prevPeer && typeof ConferenceMesh !== "undefined") {
      ConferenceMesh.applyRosterSnapshot({
        conferenceId: activeGroupCallId || `conf-${Date.now().toString(36)}`,
        originator: activeGroupOriginator || currentUser?.email,
        participants: [currentUser?.email, prevPeer, from].filter(Boolean),
        peerStatuses: {
          [String(currentUser?.email || "").toLowerCase()]: "connected",
          [String(prevPeer).toLowerCase()]: "connected",
          [String(from).toLowerCase()]: "connecting"
        },
        authoritative: false
      }, "incoming-connect-merge");
      ConferenceMesh.markPeerConnected(from);
      ConferenceMesh.broadcastFullMeshRoster("incoming-connect-merge");
    }
    if (!activeGroupCallId && !prevPeer) $("peerEmailInput").value = from;
    activePeerEmail = from;
    syncConnectionStatusStrip();
    const fromLower = String(from || "").toLowerCase();
    const meLower = (currentUser?.email || "").toLowerCase();
    if (activeGroupCallId) {
      activeGroupCallParticipants.add(meLower);
      if (fromLower) activeGroupCallParticipants.add(fromLower);
      renderGroupRosterAndHighlight();
      sendSignal({ type: "group-call-join", to: activeGroupOriginator || fromLower, from: currentUser.email, callId: activeGroupCallId, groupId: activeGroupRosterGroupId });
    }
    sendSignal({ type: "connect-response", to: from, from: currentUser.email, accepted: true, callId: activeGroupCallId || null });
    addSystemMessage(`Approved Secure PQC connection with ${getDisplayName(from)}...`);
  } else if (type === "audio") {
    if (pendingConsentSaved.cipher) {
      await syncToOriginatorCipher(pendingConsentSaved.cipher, "originator");
    }
    const prevPeer = activePeerEmail && activePeerEmail.toLowerCase() !== String(from || "").toLowerCase() ? activePeerEmail : null;
    if (prevPeer && typeof ConferenceMesh !== "undefined") {
      ConferenceMesh.applyRosterSnapshot({
        conferenceId: activeGroupCallId || `conf-${Date.now().toString(36)}`,
        originator: activeGroupOriginator || currentUser?.email,
        participants: [currentUser?.email, prevPeer, from].filter(Boolean),
        peerStatuses: {
          [String(currentUser?.email || "").toLowerCase()]: "connected",
          [String(prevPeer).toLowerCase()]: "connected",
          [String(from).toLowerCase()]: "connecting"
        },
        authoritative: false
      }, "incoming-call-merge");
      ConferenceMesh.markPeerConnected(from);
      ConferenceMesh.broadcastFullMeshRoster("incoming-call-merge");
      addSystemMessage(`Merged incoming call from ${getDisplayName(from)} into active conference with ${getDisplayName(prevPeer)}.`);
    }
    if (!activeGroupCallId && !prevPeer) $("peerEmailInput").value = from;
    activePeerEmail = from;
    syncConnectionStatusStrip();

    // Acquire mic inside the Allow click gesture (never wait for a separate pre-toggle!)
    const { track, reason } = await acquireLocalMediaTrack("audio");
    if (!track && reason) {
      addSystemMessage(`Mic unavailable (${reason}) — joining audio receive-only.`);
    }
    if (pendingLocalAudioTrack && pendingLocalAudioTrack !== track) {
      try { pendingLocalAudioTrack.stop(); } catch {}
    }

    const useExistingPc = Boolean(hasActiveP2p && isPeerConnected(from) && pc && pc.signalingState !== "closed");
    let needsAudioNegotiation = true;

    inCall = true;
    isMuted = false;
    videoEnabled = false;
    remoteVideoActive = false;
    videoRequestPending = false;
    $("muteBtn").textContent = "Mute";

    if (useExistingPc) {
      await upgradeActiveSessionMode("Audio Call");
      const existingAudioTx = findTransceiverByKind(pc, "audio");
      if (existingAudioTx && existingAudioTx.currentDirection === "sendrecv") {
        // Reuse existing active audio transceiver immediately — zero SDP renegotiation needed!
        await attachOrReplaceTrack(pc, "audio", track, false);
        pendingLocalAudioTrack = null;
        needsAudioNegotiation = false;
      } else {
        // Save track to attach ONLY after caller's audio-upgrade offer arrives (prevents duplicate m-lines!)
        pendingLocalAudioTrack = track;
        needsAudioNegotiation = true;
      }
      showCallStageUI();
      syncRemoteMediaElements(pc);
    } else {
      pendingLocalAudioTrack = track;
      needsAudioNegotiation = true;
    }

    await sendCallControl({
      type: "call-response",
      to: from,
      from: currentUser.email,
      accepted: true,
      needsAudioNegotiation
    });
    if (useExistingPc && !needsAudioNegotiation) {
      addSystemMessage(`Audio call resumed with ${getDisplayName(from)}.`);
    }
  } else if (type === "video") {
    // Acquire camera inside the Allow click gesture
    const { track, reason } = await acquireLocalMediaTrack("video");
    if (!track && reason) {
      addSystemMessage(`Local camera unavailable (${reason}) — viewing peer video only.`);
      showToast("No local camera available — you will still see the peer's video.");
    }
    if (pendingLocalVideoTrack && pendingLocalVideoTrack !== track) {
      try { pendingLocalVideoTrack.stop(); } catch {}
    }

    const existingVideoTx = findTransceiverByKind(pc, "video");
    let needsVideoNegotiation = true;
    videoRequestPending = false;
    videoEnabled = Boolean(track);
    remoteVideoActive = true;
    await upgradeActiveSessionMode("Video Call");

    if (existingVideoTx && existingVideoTx.currentDirection === "sendrecv" && pc && pc.signalingState !== "closed") {
      await attachOrReplaceTrack(pc, "video", track, false);
      pendingLocalVideoTrack = null;
      needsVideoNegotiation = false;
      showCallStageUI();
      syncRemoteMediaElements(pc);
    } else {
      // Save track to attach right after caller's video-upgrade offer sets remoteDescription (prevents duplicate m-lines!)
      pendingLocalVideoTrack = track;
      needsVideoNegotiation = true;
      showCallStageUI();
    }

    await sendCallControl({
      type: "video-response",
      to: from,
      from: currentUser.email,
      accepted: true,
      peerHasCam: Boolean(track),
      needsVideoNegotiation
    });
  } else if (type === "relay") {
    await acceptIncomingRelayOffer(pendingConsentSaved);
  }
});

$("consentDenyBtn").addEventListener("click", () => {
  if (!pendingConsent) return;
  clearIncomingConsentTimer();
  const denied = pendingConsent;
  const { type, from } = denied;
  pendingConsent = null;
  $("consentBanner").classList.add("hidden");
  if (type === "relay") {
    sendSignal({
      type: "relay-response",
      to: from,
      from: currentUser.email,
      relayId: denied.relayId,
      accepted: false
    });
    addSystemMessage(`Declined Relay message [${denied.relayId}] from ${getDisplayName(from)}.`);
    return;
  }
  const respType =
    type === "connect" ? "connect-response" : type === "audio" ? "call-response" : "video-response";
  if (type === "connect") {
    sendSignal({ type: respType, to: from, from: currentUser.email, accepted: false });
  } else {
    sendCallControl({ type: respType, to: from, from: currentUser.email, accepted: false });
  }
});

async function handleSignal(msg) {
  ErrorLogger.logAction("SIGNAL_IN", msg?.type || "unknown", {
    from: msg?.from || null,
    to: msg?.to || null,
    mode: msg?.mode || null,
    batchId: msg?.batchId || msg?.offer?.batchId || null,
    callId: msg?.callId || null,
    groupId: msg?.groupId || null,
    accepted: msg?.accepted
  });
  if (msg.type === "device-hello" || msg.type === "device-list") {
    if (currentUser && msg.email && msg.email.toLowerCase() === currentUser.email.toLowerCase()) {
      const list = Array.isArray(msg.devices) ? msg.devices : [msg];
      list.forEach((d) => {
        if (d && d.deviceId && d.deviceId !== myDeviceId) {
          knownSameAccountDevices.set(d.deviceId, { deviceId: d.deviceId, label: d.deviceLabel || d.label || "Other Device", lastSeen: Date.now() });
        }
      });
      renderMyDevicesBar();
      if (msg.type === "device-hello" && msg.deviceId !== myDeviceId) {
        sendSignal({ type: "device-list", to: msg.from || msg.email, email: currentUser.email, deviceId: myDeviceId, deviceLabel: myDeviceLabel });
      }
    }
    return;
  }
  if (msg.type === "device-bye") {
    if (msg.deviceId) knownSameAccountDevices.delete(msg.deviceId);
    renderMyDevicesBar();
    return;
  }
  if (msg.type === "group-file-offer" && msg.offer) {
    await handleIncomingFileOffer(msg.offer);
    return;
  }
  if (msg.type === "group-file-control" && msg.control) {
    const ctrl = msg.control;
    if (ctrl.kind === "file-cancel" && ctrl.batchId) {
      const b = incomingBatches.get(ctrl.batchId);
      if (b) {
        const names = Array.from(b.files.values()).map(f => f.name).join(", ") || "file";
        b.ui.actionsEl.innerHTML = "";
        b.ui.statusEl.textContent = "Cancelled by sender";
        updateFileCardStats(b.ui, { speedLabel: "↓", bytesPerSec: 0, remainingBytes: 0, cipher: b.activeCipher || CryptoLayer.getFileCipher(), route: b.routeLabel });
        for (const [, st] of b.files.entries()) {
          st.failedError = "Cancelled by sender";
          if (st.writable) { try { await st.writable.abort(); } catch {} }
          st.chunks = [];
        }
        await clearInterruptedTransferState(ctrl.batchId);
        incomingBatches.delete(ctrl.batchId);
        addSystemMessage(`Sender cancelled/terminated transfer of "${names}".`);
        showToast(`Sender cancelled transfer of "${names}".`, 4500);
      }
      const outB = outgoingBatches.get(ctrl.batchId);
      if (outB) {
        outB.cancelled = true;
        outB.paused = false;
        outgoingBatches.delete(ctrl.batchId);
      }
    }
    return;
  }
  if (msg.type === "group-file-accept") {
    const accPeer = String(msg.from || "").trim().toLowerCase();
    const gApproval = pendingGroupFileApprovals.get(msg.batchId);
    if (gApproval && accPeer) {
      gApproval.accepted.add(accPeer);
    }
    const dcOpen = Boolean(dataChannel && dataChannel.readyState === "open" && CryptoLayer.isReady() && activePeerEmail && activePeerEmail.toLowerCase() === accPeer);
    if (!dcOpen && accPeer) {
      addSystemMessage(`${getDisplayName(accPeer)} accepted file batch ${String(msg.batchId || "").slice(0, 8)} — auto-reconnecting P2P...`);
      try {
        await openPqcTextOffer(accPeer);
      } catch (err) {
        ErrorLogger.warn("WEBRTC", "Auto-reconnect on group-file-accept failed", err);
      }
    } else {
      addSystemMessage(`${getDisplayName(accPeer)} accepted file batch ${String(msg.batchId || "").slice(0, 8)}.`);
    }
    return;
  }
  if (msg.type === "group-invite" && msg.group) {
    const grp = msg.group;
    if (grp && grp.id && !savedGroups.some(g => g.id === grp.id)) {
      savedGroups.unshift(grp);
      await Vault.setLocal("savedGroups", savedGroups).catch(() => {});
      renderGroupsBar();
      addSystemMessage(`Joined group "${grp.name}" invited by ${getDisplayName(msg.from)}.`);
      showToast(`Group invite: ${grp.name}`);
    }
    return;
  }
  if (msg.type === "presence-ping") {
    sendSignal({
      type: "presence-pong",
      to: msg.from,
      from: currentUser.email,
      probeId: msg.probeId || null,
      dnd: isDndActive()
    });
    return;
  } else if (msg.type === "presence-pong" || msg.type === "peer-online" || msg.type === "pong-presence") {
    handlePresencePong(msg);
    return;
  } else if (msg.type === "peer-list" || msg.type === "online-users" || msg.type === "presence-list") {
    const peers = Array.isArray(msg.peers) ? msg.peers : (Array.isArray(msg.users) ? msg.users : []);
    peers.forEach((p) => {
      const em = String(typeof p === "string" ? p : (p?.email || p?.from || "")).trim().toLowerCase();
      if (em) onlineContacts.set(em, { online: true, dnd: Boolean(p?.dnd), ts: Date.now() });
    });
    renderHistoryChips();
    renderGroupRosterAndHighlight();
    return;
  } else if (msg.type === "presence-offline") {
    const senderLower = String(msg.from || msg.email || msg.peer || msg.probeEmail || "").trim().toLowerCase();
    if (senderLower && onlineContacts.delete(senderLower)) {
      renderHistoryChips();
    }
    return;
  } else if (msg.type === "relay-offer") {
    handleIncomingRelayOffer(msg);
    return;
  } else if (msg.type === "relay-response") {
    await handleIncomingRelayResponse(msg);
    return;
  } else if (msg.type === "relay-payload") {
    await handleIncomingRelayPayload(msg);
    return;
  } else if (msg.type === "relay-delivered") {
    await handleIncomingRelayDelivered(msg);
    return;
  } else if (msg.type === "group-typing-relay") {
    const sender = msg.from || msg.sender;
    if (sender && String(sender).toLowerCase() !== String(currentUser?.email || "").toLowerCase()) {
      $("typingUser").textContent = `${getDisplayName(sender)} is typing`;
      $("typingIndicator").classList.remove("hidden");
      clearTimeout(remoteTypingTimer);
      remoteTypingTimer = setTimeout(() => $("typingIndicator").classList.add("hidden"), 2500);
    }
    return;
  } else if (msg.type === "cipher-change-propose") {
    const propId = msg.proposalId;
    const targetCipher = normalizeSessionCipherValue(msg.cipher);
    const fromPeer = String(msg.from || "").trim().toLowerCase();
    if (!propId || !fromPeer) return;
    const ackOk = Boolean(targetCipher);
    sendSignal({
      type: "cipher-change-ack",
      to: msg.from,
      from: currentUser?.email,
      proposalId: propId,
      cipher: targetCipher,
      accepted: ackOk
    });
    if (ackOk) {
      addSystemMessage(`Cipher proposal verified (${targetCipher}) for ${getDisplayName(fromPeer)} — awaiting commit.`);
    }
    return;
  } else if (msg.type === "cipher-change-ack") {
    const p = pendingCipherQuorum.get(msg.proposalId);
    if (p) {
      const peerEm = String(msg.from || "").trim().toLowerCase();
      if (msg.accepted && normalizeSessionCipherValue(msg.cipher) === p.cipher) {
        p.acked.add(peerEm);
      } else {
        p.rejected.add(peerEm);
      }
      if (typeof p.check === "function") p.check();
    }
    return;
  } else if (msg.type === "cipher-change-commit") {
    const targetCipher = normalizeSessionCipherValue(msg.cipher);
    const verifiedPeers = Array.isArray(msg.verifiedPeers) ? msg.verifiedPeers : [];
    cipherEpoch = Math.max(cipherEpoch, Number(msg.epoch || 0));
    cipherHandshakeDone = true;
    await CryptoLayer.setFileCipher(targetCipher);
    const sel = $("cipherSelect");
    if (sel) sel.value = targetCipher;
    syncCipherSelectUI(targetCipher);
    setPqcRekeying(false);
    addSystemMessage(`Cipher handshake verified across all ${Math.max(1, verifiedPeers.length)} peer(s): ${targetCipher}`);
    return;
  } else if (msg.type === "cipher-change-abort") {
    const revertCipher = normalizeSessionCipherValue(msg.revertCipher || "ML-KEM-1024+AES-GCM-256");
    await CryptoLayer.setFileCipher(revertCipher);
    const sel = $("cipherSelect");
    if (sel) sel.value = revertCipher;
    syncCipherSelectUI(revertCipher);
    setPqcRekeying(false);
    addSystemMessage(`Cipher change aborted by ${getDisplayName(msg.from)} — reverted to ${revertCipher}.`);
    return;
  } else if (msg.type === "group-chat-relay" && msg.payload) {
    const p = msg.payload;
    addChatMessage({ id: p.id, sender: p.sender || msg.from, text: p.text, isMe: false });
    sendSignal({ type: "group-chat-ack", to: msg.from, from: currentUser?.email, msgId: p.id });
    return;
  } else if (msg.type === "group-hello-probe") {
    sendSignal({
      type: "group-hello-ack",
      to: msg.from,
      from: currentUser?.email,
      msgId: msg.msgId,
      groupId: msg.groupId || null,
      ts: Date.now()
    });
    return;
  } else if (msg.type === "group-hello-ack") {
    const rec = groupMeshState.helloAcks;
    if (rec && rec.msgId === msg.msgId) {
      const ackFrom = String(msg.from || "").trim().toLowerCase();
      rec.pending.delete(ackFrom);
      rec.received.add(ackFrom);
      updateMessageStatus(msg.msgId, "received");
      addSystemMessage(`Hello ACK from ${getDisplayName(ackFrom)} (${rec.received.size}/${rec.total} verified).`);
    }
    return;
  } else if (msg.type === "group-chat-ack") {
    if (msg.msgId) updateMessageStatus(msg.msgId, "received");
    addSystemMessage(`Message delivery ACK from ${getDisplayName(msg.from)}.`);
    return;
  } else if (msg.type === "group-terminate-request") {
    const senderLower = String(msg.from || "").trim().toLowerCase();
    const meLower = (currentUser?.email || "").trim().toLowerCase();
    const targetLower = String(msg.target || "").trim().toLowerCase();
    const isTargetedAtMe = !targetLower || targetLower === meLower;
    const isFromHost = activeGroupOriginator && senderLower === activeGroupOriginator.toLowerCase();
    sendSignal({ type: "group-terminate-ack", to: msg.from, from: currentUser?.email, groupId: msg.groupId || null });
    if (isTargetedAtMe && (isFromHost || !activeGroupCallId)) {
      await terminateAllConnections(false, true);
      addSystemMessage(`Connection terminated by ${getDisplayName(msg.from)} (ACK sent).`);
    } else if (senderLower) {
      groupMeshState.connected.delete(senderLower);
      activeGroupCallParticipants.delete(senderLower);
      peerSessions.delete(senderLower);
      syncGroupFlashingRoster(false);
      renderGroupRosterAndHighlight();
      addSystemMessage(`${getDisplayName(msg.from)} left/terminated their side (ACK sent; group remains active).`);
    }
    return;
  } else if (msg.type === "group-terminate-ack") {
    const em = String(msg.from || "").trim().toLowerCase();
    const rec = groupMeshState.pendingTermAck.get(em);
    if (rec) rec.acked = true;
    groupMeshState.connected.delete(em);
    syncGroupFlashingRoster(false);
    if (Array.from(groupMeshState.pendingTermAck.values()).every(v => v.acked) && typeof window.__scTermCheckFn === "function") {
      window.__scTermCheckFn();
    }
    return;
  } else if (msg.type === "hangup") {
    const hPeer = String(msg.from || "").trim().toLowerCase();
    if (hPeer && groupMeshState.members.has(hPeer)) {
      groupMeshState.connected.delete(hPeer);
      activeGroupCallParticipants.delete(hPeer);
      peerSessions.delete(hPeer);
      syncGroupFlashingRoster(false);
      renderGroupRosterAndHighlight();
      scheduleGroupMemberReconnect(hPeer);
    } else {
      activeGroupCallId = null;
      activeGroupCallParticipants.clear();
      renderGroupRosterAndHighlight();
      await terminateAllConnections(false, true);
    }
    addSystemMessage(`${getDisplayName(msg.from)} ended the connection.`);
  } else if (msg.type === "video-off") {
    clearAllVideoArtifacts();
    await upgradeActiveSessionMode("Audio Call");
    syncCallButtonsUI();
    addSystemMessage(`${getDisplayName(msg.from)} turned Video Off — audio call remains active.`);
    showToast(`${getDisplayName(msg.from)} turned Video Off — audio remains active.`);
    return;
  } else if (msg.type === "call-end") {
    if (msg.from) activeGroupCallParticipants.delete(String(msg.from).toLowerCase());
    if (activeGroupCallParticipants.size === 0) activeGroupCallId = null;
    renderGroupRosterAndHighlight();
    // Ends Audio/Video call ONLY — keeps pc, dataChannel, crypto, chat, and files LIVE!
    await endActiveCallMedia(false);
  } else if (msg.type === "request-timeout") {
    dismissMissedIncomingConsent(msg.from, msg.reqType || "call", msg.sentAt || new Date().toISOString());
    return;
  } else if (msg.type === "connect-request") {
    if (isDndActive()) {
      sendSignal({
        type: "connect-response",
        to: msg.from,
        from: currentUser.email,
        accepted: false,
        dnd: true,
        reason: "User is currently in Do Not Disturb (DND) mode."
      });
      addSystemMessage(`Blocked connection request from ${getDisplayName(msg.from)} (DND active).`);
      return;
    }
    if (ringSoundEnabled) playRingBeepOnce();
    showConsentPrompt("connect", msg.from, { sentAt: msg.sentAt, cipher: msg.cipher || null });
  } else if (msg.type === "connect-response") {
    clearOutgoingRequestTimer();
    const fromLower = String(msg.from || "").trim().toLowerCase();
    if (msg.accepted) {
      addSystemMessage(`${getDisplayName(msg.from)} approved the Secure PQC connection.`);
      if (groupMeshState.members.has(fromLower) || getSelectedGroup()) {
        groupMeshState.members.add(fromLower);
        markGroupMemberConnected(fromLower);
        broadcastGroupRosterSync(groupMeshState.groupId || activeGroupId);
      }
      ConferenceMesh.markPeerConnected(msg.from, msg.fromDeviceId || null);
      await openPqcTextOffer(msg.from);
    } else if (msg.dnd) {
      addSystemMessage(`${getDisplayName(msg.from)} is currently in Do Not Disturb (DND) mode.`);
      showToast(`${getDisplayName(msg.from)} is in DND mode — you can queue a Voicemail or Text Relay.`, 4000);
      openRelayComposerModal(msg.from, { dnd: true });
    } else {
      addSystemMessage(`${getDisplayName(msg.from)} denied the connection request.`);
    }
  } else if (msg.type === "call-request") {
    if (isDndActive()) {
      await sendCallControl({
        type: "call-response",
        to: msg.from,
        from: currentUser.email,
        accepted: false,
        dnd: true,
        reason: "User is currently in Do Not Disturb (DND) mode."
      });
      addSystemMessage(`Blocked incoming call from ${getDisplayName(msg.from)} (DND active).`);
      return;
    }
    if (inCall && activePeerEmail && String(activePeerEmail).toLowerCase() !== String(msg.from || "").toLowerCase()) {
      ConferenceMesh.applyRosterSnapshot({
        conferenceId: msg.conferenceId || msg.callId || activeGroupCallId || `conf-${Date.now().toString(36)}`,
        originator: msg.originator || activeGroupOriginator || currentUser.email,
        participants: [currentUser.email, activePeerEmail, msg.from],
        authoritative: false
      }, "incoming-call-while-in-call");
      addSystemMessage(`Multi-party A/V disabled in v2.7.134 — merged ${getDisplayName(msg.from)} into text-only conference mesh.`);
      await endActiveCallMedia(false);
      return;
    }
    if (ringSoundEnabled) playRingBeepOnce();
    showConsentPrompt("audio", msg.from, { hasActiveP2p: Boolean(msg.hasActiveP2p || msg.viaDc), sentAt: msg.sentAt, cipher: msg.cipher || null });
  } else if (msg.type === "call-response") {
    clearOutgoingRequestTimer();
    if (msg.accepted) {
      addSystemMessage(`${getDisplayName(msg.from)} accepted the audio call.`);
      await startAudioOffer(msg.from, msg.needsAudioNegotiation !== false);
    } else if (msg.dnd) {
      addSystemMessage(`${getDisplayName(msg.from)} is currently in Do Not Disturb (DND) mode.`);
      showToast(`${getDisplayName(msg.from)} is in DND mode — queue a Voicemail or Text Relay until DND is off.`, 4500);
      openRelayComposerModal(msg.from, { dnd: true });
    } else if (msg.reason) {
      addSystemMessage(`${getDisplayName(msg.from)}: ${msg.reason}`);
      showToast(`${getDisplayName(msg.from)}: ${msg.reason}`);
    } else {
      addSystemMessage(`${getDisplayName(msg.from)} declined the audio call.`);
    }
  } else if (msg.type === "video-request") {
    if (!inCall) {
      await sendCallControl({
        type: "video-response",
        to: msg.from,
        from: currentUser.email,
        accepted: false,
        reason: "No active audio call to upgrade."
      });
      return;
    }
    showConsentPrompt("video", msg.from);
  } else if (msg.type === "video-response") {
    videoRequestPending = false;
    if (msg.accepted) {
      addSystemMessage(`${getDisplayName(msg.from)} approved video.`);
      await startVideoUpgradeAsOfferer(msg.peerHasCam !== false, msg.needsVideoNegotiation !== false);
    } else if (msg.reason) {
      syncCallButtonsUI();
      addSystemMessage(`${getDisplayName(msg.from)}: ${msg.reason}`);
      showToast(`${getDisplayName(msg.from)}: ${msg.reason}`);
    } else {
      syncCallButtonsUI();
      addSystemMessage(`${getDisplayName(msg.from)} declined video.`);
    }
  } else if (msg.type === "offer") {
    $("peerEmailInput").value = msg.from;
    const isMediaUpgrade = msg.mode === "video-upgrade" || msg.mode === "audio-upgrade";
    let localPc = pc;

    if (isMediaUpgrade) {
      if (!localPc || localPc.signalingState === "closed") {
        addSystemMessage(`Ignored ${msg.mode} (no active peer connection).`);
        return;
      }
      if (localPc.signalingState !== "stable") {
        console.warn(`Secure Comm: ${msg.mode} offer arrived in state:`, localPc.signalingState);
        return;
      }
    } else {
      isCallOriginator = false;
      localPc = createPeerConnection(msg.from);
    }

    const offerEpoch = pcEpoch;
    const offerHandshakeId = msg.handshakeId || `${offerEpoch}-${msg.from}`;
    let pqcResp = null;
    if (!isMediaUpgrade && msg.pqcInit) {
      try {
        pqcResp = await CryptoLayer.respondHandshake(msg.pqcInit, String(msg.from || "").trim().toLowerCase());
      } catch (err) {
        addSystemMessage("Encryption handshake failed: " + err.message);
        return;
      }
      if (pc !== localPc || pcEpoch !== offerEpoch || localPc.signalingState === "closed") {
        ErrorLogger.warn("CRYPTO", `Dropped stale offer handshake (${offerHandshakeId}) after epoch change`);
        return;
      }
    }

    if (msg.cipher && !isCallOriginator) {
      await syncToOriginatorCipher(msg.cipher, "originator");
    }
    try {
      await localPc.setRemoteDescription(new RTCSessionDescription(msg.offer));
      if (pc !== localPc || pcEpoch !== offerEpoch || localPc.signalingState === "closed") return;
      if (pqcResp) updatePqcIndicator(true);
      await flushPendingIceCandidates(localPc);
      if (pc !== localPc || pcEpoch !== offerEpoch || localPc.signalingState !== "have-remote-offer") return;

      // Attach answerer's pending audio/video track AFTER setRemoteDescription so Unified Plan matches the exact m-line!
      if (msg.mode === "audio" || msg.mode === "audio-upgrade") {
        if (!activeSessionId) {
          await startHistorySession(msg.from, "Audio Call");
        } else {
          await upgradeActiveSessionMode("Audio Call");
        }
        inCall = true;
        isMuted = false;
        videoEnabled = false;
        remoteVideoActive = false;
        videoRequestPending = false;
        $("muteBtn").textContent = "Mute";

        let audioTrack = pendingLocalAudioTrack;
        pendingLocalAudioTrack = null;
        if (!audioTrack) {
          const acq = await acquireLocalMediaTrack("audio");
          audioTrack = acq.track;
        }
        if (pc !== localPc || pcEpoch !== offerEpoch || localPc.signalingState !== "have-remote-offer") {
          if (audioTrack) audioTrack.stop();
          return;
        }
        await attachOrReplaceTrack(localPc, "audio", audioTrack, false);
        showCallStageUI();
      } else if (msg.mode === "video-upgrade") {
        inCall = true;
        videoRequestPending = false;
        let videoTrack = pendingLocalVideoTrack;
        pendingLocalVideoTrack = null;
        if (videoTrack) {
          await attachOrReplaceTrack(localPc, "video", videoTrack, false);
          videoEnabled = true;
        }
        remoteVideoActive = true;
        await upgradeActiveSessionMode("Video Call");
        showCallStageUI();
      }

      const answer = await localPc.createAnswer();
      if (pc !== localPc || pcEpoch !== offerEpoch || localPc.signalingState !== "have-remote-offer") return;
      await localPc.setLocalDescription(answer);
      if (isMediaUpgrade) {
        await sendCallControl({ type: "answer", to: msg.from, from: currentUser.email, answer });
      } else {
        sendSignal({ type: "answer", to: msg.from, from: currentUser.email, answer, pqcResp });
      }
      if (inCall) syncRemoteMediaElements(localPc);
    } catch (err) {
      ErrorLogger.capture("CALL", `Offer failed (${msg.mode}, state=${localPc.signalingState})`, err);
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
        await CryptoLayer.finalizeHandshake(msg.pqcResp, String(msg.from || "").trim().toLowerCase());
      } catch (err) {
        addSystemMessage("Encryption handshake failed: " + err.message);
        return;
      }
      if (pc !== localPc || pcEpoch !== answerEpoch || localPc.signalingState !== "have-local-offer") {
        ErrorLogger.warn("CRYPTO", `Dropped stale answer handshake at epoch ${answerEpoch}`);
        return;
      }
    }
    try {
      await localPc.setRemoteDescription(new RTCSessionDescription(msg.answer));
      if (pc !== localPc || pcEpoch !== answerEpoch || localPc.signalingState === "closed") return;
      if (msg.pqcResp) updatePqcIndicator(true);
      await flushPendingIceCandidates(localPc);
      if (inCall) syncRemoteMediaElements(localPc);
    } catch (err) {
      ErrorLogger.capture("CALL", `Answer failed (state=${localPc.signalingState})`, err);
      addSystemMessage(`Answer failed (${localPc.signalingState}): ${err?.name || "Error"}`);
    }
  } else if (msg.type === "group-call-join") {
    const joiner = String(msg.from || "").trim().toLowerCase();
    if (joiner) {
      callTerminatedState = false;
      activeGroupCallParticipants.add(joiner);
      if (currentUser?.email) activeGroupCallParticipants.add(currentUser.email.toLowerCase());
      renderGroupRosterAndHighlight();
      addInlineJoinNotice(joiner);
      if (isGroupOriginator()) {
        broadcastGroupRosterSync(msg.groupId || activeGroupRosterGroupId || activeGroupId);
      }
    }
    return;
  } else if (msg.type === "group-call-removed") {
    const target = String(msg.target || "").trim().toLowerCase();
    const meLower = (currentUser?.email || "").toLowerCase();
    if (target === meLower) {
      callTerminatedState = true;
      clearGroupCallStateHard();
      await endActiveCallMedia(false);
      showToast(`Removed from the call by ${getDisplayName(msg.from)}.`);
      addSystemMessage(`Removed from the call by ${getDisplayName(msg.from)}.`);
    } else if (target) {
      activeGroupCallParticipants.delete(target);
      peerSessions.delete(target);
      renderGroupRosterAndHighlight();
      addSystemMessage(`User ${getDisplayName(target)} was removed from the call by ${getDisplayName(msg.from)}.`);
    }
    return;
  } else if (msg.type === "group-cipher-sync" && msg.cipher) {
    const msgEpoch = typeof msg.epoch === "number" ? msg.epoch : 0;
    if (cipherHandshakeDone && msgEpoch <= cipherEpoch && msg.reason === "dc-open") {
      return;
    }
    const target = normalizeSessionCipherValue(msg.cipher);
    const synced = await CryptoLayer.setFileCipher(target);
    const sel = $("cipherSelect");
    if (sel) sel.value = synced;
    syncCipherSelectUI(synced);
    addSystemMessage(`Cipher synchronized & verified: ${synced} (from ${getDisplayName(msg.from)}).`);
    return;
  } else if (msg.type === "group-call-roster") {
    if (msg.cipher && CryptoLayer.setFileCipher) {
      CryptoLayer.setFileCipher(msg.cipher).then(() => syncCipherSelectUI(msg.cipher)).catch(() => {});
    }
    activeGroupCallId = msg.callId || msg.groupId || activeGroupCallId || "active-group-call";
    if (msg.originator) activeGroupOriginator = String(msg.originator).trim().toLowerCase();
    if (msg.groupId) activeGroupRosterGroupId = msg.groupId;
    const parts = (Array.isArray(msg.participants) ? msg.participants : []).map(e => String(e || "").trim().toLowerCase()).filter(Boolean);
    activeGroupCallParticipants = new Set(parts);
    const meLower = (currentUser?.email || "").trim().toLowerCase();
    parts.forEach(p => { if (p && p !== meLower) groupMeshState.connected.add(p); });
    callTerminatedState = false;
    syncGroupFlashingRoster(false);
    renderGroupRosterAndHighlight();
    return;
  } else if (msg.type === "group-call-terminate") {
    const senderLower = String(msg.from || "").trim().toLowerCase();
    if (senderLower) {
      activeGroupCallParticipants.delete(senderLower);
      peerSessions.delete(senderLower);
      renderGroupRosterAndHighlight();
      addSystemMessage(`${getDisplayName(senderLower)} left the multi-party call (room remains active for others).`);
    }
    return;
  } else if (msg.type === "call-recording-state") {
    if ($("recordingFlashBanner")) $("recordingFlashBanner").classList.toggle("hidden", !msg.recording);
    addSystemMessage(msg.recording ? "recording" : "Recording stopped.");
    return;
  } else if (msg.type === "call-recording-offer") {
    if (confirm(`${getDisplayName(msg.from)} shared call recording "${msg.fileName}". Accept and save?`)) {
      const bytes = fromB64(msg.b64);
      const blob = new Blob([bytes], { type: msg.mime || "audio/webm" });
      if (chrome.downloads && typeof chrome.downloads.download === "function") {
        await saveBlobWithChromeDownloads(blob, sanitizeFileName(msg.fileName)).catch(() => {});
      }
      showToast("Saved shared call recording.");
    }
    return;
  } else if (msg.type === "conference-invite") {
    const invFrom = String(msg.from || "").trim().toLowerCase();
    const isGlareOpening = Boolean(
      activePeerEmail &&
      invFrom === activePeerEmail.toLowerCase() &&
      pc &&
      pc.signalingState !== "closed" &&
      (!dataChannel || dataChannel.readyState !== "open") &&
      lastPeerActivityTs > 0 &&
      (Date.now() - lastPeerActivityTs) < 8000
    );
    ConferenceMesh.applyRosterSnapshot({ ...msg, authoritative: false }, "conference-invite");
    if (isGlareOpening) {
      ErrorLogger.logAction("MESH_DBG", "conference_invite_glare_deferred", { from: invFrom, sigState: pc?.signalingState });
      addSystemMessage(`Deferred conference-invite cipher sync from ${getDisplayName(msg.from)} (P2P handshake in progress).`);
      return;
    }
    if (msg.cipher) {
      syncToOriginatorCipher(msg.cipher, "conference-host").catch(() => {});
    }
    addSystemMessage(`Conference invite from ${getDisplayName(msg.from)} (${(msg.participants || []).length} parties).`);
    return;
  } else if (msg.type === "conference-roster") {
    ConferenceMesh.applyRosterSnapshot(msg, "conference-roster");
    return;
  } else if (msg.type === "conference-leave") {
    ConferenceMesh.markPeerLeft(msg.from, "left conference");
    const leaver = String(msg.from || "").trim().toLowerCase();
    if (leaver) {
      activeGroupCallParticipants.delete(leaver);
      addedByMeParticipants.delete(leaver);
      peerSessions.delete(leaver);
      onlineContacts.delete(leaver);
    }
    renderGroupRosterAndHighlight();
    broadcastGroupRosterSync(msg.groupId || activeGroupRosterGroupId || activeGroupId);
    addSystemMessage(`${getDisplayName(leaver)} left the conference call.`);
    return;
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
  localStream.getAudioTracks().forEach((t) => (t.enabled = !isMuted));
  $("muteBtn").textContent = isMuted ? "Unmute" : "Mute";
});

async function requestVideoUpgrade() {
  if (!activePeerEmail || !pc || !inCall) return;
  if (videoEnabled || videoRequestPending) return;
  await detectHardware();
  if (!hardwareState.hasCam) {
    addSystemMessage("Video unavailable: no camera detected on this machine.");
    showToast("No camera detected on this machine.");
    return;
  }
  const camPermOk = await isMediaPermissionEnabled("video");
  if (!camPermOk) {
    openMediaPermPrompt("video", () => requestVideoUpgrade());
    return;
  }
  videoRequestPending = true;
  syncCallButtonsUI();
  await sendCallControl({ type: "video-request", to: activePeerEmail, from: currentUser.email });
  addSystemMessage(`Requested video with ${getDisplayName(activePeerEmail)}...`);
}

$("camBtn").addEventListener("click", requestVideoUpgrade);

async function handleTurnOffVideoKeepAudio() {
  if (!videoEnabled && !remoteVideoActive) return;
  clearAllVideoArtifacts();
  if (activePeerEmail) {
    await sendCallControl({ type: "video-off", to: activePeerEmail, from: currentUser?.email }).catch(() => {});
  }
  await upgradeActiveSessionMode("Audio Call");
  syncCallButtonsUI();
  addSystemMessage("Video turned off — all video artifacts cleared; staying on Audio Call.");
  showToast("Video off — audio call active.");
}
if ($("videoOffBtn")) $("videoOffBtn").addEventListener("click", handleTurnOffVideoKeepAudio);


async function handleEndCallOnly() {
  // Ends ONLY the audio/video call — secure connection stays live for text, files, or re-initiating calls!
  await endActiveCallMedia(true);
}

function handleDisconnect() {
  const endCallOnlyBtn = $("endCallOnlyFromModalBtn");
  if (endCallOnlyBtn) {
    if (inCall) endCallOnlyBtn.classList.remove("hidden");
    else endCallOnlyBtn.classList.add("hidden");
  }
  $("disconnectConfirmModal").classList.remove("hidden");
}

$("hangupBtn").addEventListener("click", handleEndCallOnly);

async function handleTerminateAllAndReconnect() {
  addSystemMessage("Terminate All: tearing down all P2P, mesh, and call connections...");
  showToast("Terminating all connections & reconnecting...", 3000);
  clearGroupMeshTimers();
  groupMeshState.members.clear();
  groupMeshState.connected.clear();
  groupMeshState.failed.clear();
  await terminateAllConnections(true, true);
  closeSignalingSocket();
  await new Promise((r) => setTimeout(r, 250));
  connectSignaling();
  addSystemMessage("Reconnected to signaling server after full teardown.");
}
if ($("terminateAllBtn")) {
  $("terminateAllBtn").addEventListener("click", handleTerminateAllAndReconnect);
}
if ($("toggleSignalLogBtn")) {
  $("toggleSignalLogBtn").addEventListener("click", () => {
    const log = $("signalLog");
    const btn = $("toggleSignalLogBtn");
    if (!log || !btn) return;
    const isExp = log.classList.toggle("expanded");
    btn.textContent = isExp ? "Collapse" : "Expand";
  });
}
if ($("verboseDebugChk")) {
  $("verboseDebugChk").checked = ErrorLogger.isVerboseEnabled();
}

$("disconnectBtn").addEventListener("click", handleDisconnect);
$("connectBtn").addEventListener("click", requestPqcConnection);
$("callBtn").addEventListener("click", requestAudioCall);
if ($("pingGroupBtn")) {
  $("pingGroupBtn").addEventListener("click", async () => {
    const grp = getSelectedGroup();
    if (!grp) return showToast("Select a group first.");
    await pingGroupMembers(grp);
  });
}

if ($("deleteGroupBtn")) {
  $("deleteGroupBtn").addEventListener("click", async () => {
    const grp = getSelectedGroup();
    if (!grp) return showToast("Select a group first.");
    if (!confirm(`Delete group "${grp.name}"?`)) return;
    savedGroups = savedGroups.filter(g => g.id !== grp.id);
    activeGroupId = null;
    await Vault.setLocal("savedGroups", savedGroups).catch(() => {});
    if ($("peerEmailInput")) $("peerEmailInput").value = "";
    renderGroupsBar();
    syncConnectionStatusStrip();
    showToast(`Deleted group "${grp.name}"`);
    addSystemMessage(`Deleted group "${grp.name}".`);
  });
}

if ($("relayBtn")) {
  $("relayBtn").addEventListener("click", () => {
    const grp = getSelectedGroup();
    if (grp && Array.isArray(grp.members) && grp.members.length > 0) {
      const firstMember = grp.members.find(m => !currentUser || m.toLowerCase() !== currentUser.email.toLowerCase());
      if (!firstMember) return addSystemMessage("No other members in this group.");
      openRelayComposerModal(firstMember);
      showToast(`Group Relay targeting ${grp.name} (${grp.members.length} members).`, 3500);
      return;
    }
    const peerEmail = ($("peerEmailInput")?.value || "").trim();
    if (!peerEmail) return addSystemMessage("Enter or select a contact's email address first.");
    openRelayComposerModal(peerEmail);
  });
}

// --- Send Message + Typing Indicator ---
async function sendMessage() {
  const text = $("msgInput").value.trim();
  if (!text) return;
  const meLower = String(currentUser?.email || "").trim().toLowerCase();
  const openChs = getOpenPeerChannels();
  const readyChannels = openChs.filter(c => c?.dc && c.dc.readyState === "open" && CryptoLayer.isReady(c.email));
  const activeKey = String(activePeerEmail || "").trim().toLowerCase();
  const activeRec = activeKey ? getPeerTransport(activeKey) : null;

  const targets = new Map();
  for (const ch of readyChannels) {
    targets.set(String(ch.email).toLowerCase(), ch.dc);
  }
  if (activeRec?.dc && activeRec.dc.readyState === "open" && CryptoLayer.isReady(activeKey)) {
    targets.set(activeKey, activeRec.dc);
  }
  if (targets.size === 0 && dataChannel && dataChannel.readyState === "open" && CryptoLayer.isReady()) {
    targets.set(activeKey || "__default__", dataChannel);
  }

  const meshPeersForFallback = Array.from(new Set([
    ...((typeof ConferenceMesh !== "undefined" && ConferenceMesh?.getRemotePeers) ? ConferenceMesh.getRemotePeers() : []),
    ...((activeGroupId ? (savedGroups.find(g => g.id === activeGroupId)?.members || []) : [])),
    ...Array.from(activeGroupCallParticipants || []),
    ...Array.from(peerSessions.keys())
  ])).map(p => String(p || "").trim().toLowerCase()).filter(p => p && p !== meLower);
  if (targets.size === 0 && meshPeersForFallback.length === 0) {
    ErrorLogger.warn("CHAT", "Send blocked: no ready peer DataChannel", {
      activePeerEmail,
      openChCount: openChs.length,
      meshPeers: meshPeersForFallback
    });
    addSystemMessage("Encrypted session not established yet. Connect to a peer first.");
    return;
  }

  const id = crypto.randomUUID();
  const ts = formatDateTime(new Date());
  const activeGrp = savedGroups.find(g => g.id === activeGroupId);
  const payloadObj = { kind: "chat", id, sender: currentUser.email, text, groupId: activeGrp?.id || null, groupName: activeGrp?.name || null };
  let sentCount = 0;

  for (const [peerEmail, dc] of targets.entries()) {
    try {
      const peerArg = peerEmail === "__default__" ? null : peerEmail;
      const encrypted = await CryptoLayer.encryptText(JSON.stringify(payloadObj), peerArg);
      dc.send(encrypted);
      sentCount++;
    } catch (err) {
      ErrorLogger.warn("CRYPTO", `Per-peer encrypt failed for ${peerEmail}`, err);
    }
  }

  if (sentCount === 0 && meshPeersForFallback.length === 0) {
    addSystemMessage("Send failed: could not encrypt for any connected peer.");
    return;
  }

  // Relay fallback for conference/group peers that are not yet PQC-ready on a DataChannel
  for (const p of meshPeersForFallback) {
    if (!targets.has(p)) {
      sendSignal({ type: "group-chat-relay", to: p, from: currentUser.email, conferenceId: activeGroupCallId || null, payload: payloadObj });
    }
  }

  addChatMessage({ id, sender: currentUser.email, text, isMe: true, status: "sent" });
  recordTranscriptMessage({ id, sender: currentUser.email, isMe: true, text, ts, status: "sent" });
  flushPendingReadReceipts(true);
  $("msgInput").value = "";
  $("msgInput").focus();
}

window.addEventListener("focus", () => flushPendingReadReceipts());
$("msgInput").addEventListener("focus", () => flushPendingReadReceipts(true));
$("chatLog").addEventListener("click", () => flushPendingReadReceipts(true));
$("chatLog").addEventListener("scroll", () => {
  if (readReceiptScrollTimer) clearTimeout(readReceiptScrollTimer);
  readReceiptScrollTimer = setTimeout(() => flushPendingReadReceipts(), 120);
});

$("sendBtn").addEventListener("click", () => getSelectedGroup() ? sendGroupMessageWithAck() : sendMessage());
$("msgInput").addEventListener("keydown", (e) => {
  if (e.key === "Enter") {
    sendMessage();
    return;
  }
  if (!typingTimer && currentUser?.email) {
    const meLower = String(currentUser.email).trim().toLowerCase();
    const typingObj = { kind: "typing", sender: currentUser.email, ts: Date.now() };
    const openChs = getOpenPeerChannels();
    const sentDcPeers = new Set();
    for (const ch of openChs) {
      const peerEm = String(ch?.email || "").trim().toLowerCase();
      if (!peerEm || peerEm === meLower || !ch.dc || ch.dc.readyState !== "open") continue;
      if (CryptoLayer.isReady(peerEm)) {
        CryptoLayer.encryptText(JSON.stringify(typingObj), peerEm)
          .then(enc => { if (ch.dc && ch.dc.readyState === "open") ch.dc.send(enc); })
          .catch(() => {});
        sentDcPeers.add(peerEm);
      }
    }
    const meshPeers = Array.from(new Set([
      ...((typeof ConferenceMesh !== "undefined" && ConferenceMesh?.getRemotePeers) ? ConferenceMesh.getRemotePeers() : []),
      ...((activeGroupId ? (savedGroups.find(g => g.id === activeGroupId)?.members || []) : [])),
      ...Array.from(activeGroupCallParticipants || []),
      ...Array.from(peerSessions.keys())
    ])).map(p => String(p || "").trim().toLowerCase()).filter(p => p && p !== meLower);
    for (const p of meshPeers) {
      if (!sentDcPeers.has(p)) {
        sendSignal({ type: "group-typing-relay", to: p, from: currentUser.email, groupId: activeGroupId || null, ts: typingObj.ts });
      }
    }
    typingTimer = setTimeout(() => { typingTimer = null; }, 1200);
  }
});

// --- Import Contacts (Google People API with Consent & Multi-Select) ---
function openContactsModal() {
  if (currentUser && currentUser.authType === "non-gmail-2fa") {
    showToast("Google Contacts import requires Sign in with Google. Type any email directly to connect!", 4000);
    return;
  }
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

if ($("importContactsBtn")) $("importContactsBtn").addEventListener("click", () => { $("menuBar")?.classList.add("hidden"); openContactsModal(); });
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
    cryptoSuite: CryptoLayer.getSuite() || "None",
    conferenceMesh: ConferenceMesh.getDebugSnapshot()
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
    tag.textContent = `${e.level} • ${e.source}${e.version ? ` • v${e.version}` : " • legacy"}`;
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


// --- Presence Check & Encrypted Voice/Text Message Relay Engine ---
function formatDuration(sec) {
  const s = Math.max(0, Math.round(Number(sec) || 0));
  const m = Math.floor(s / 60);
  const rem = s % 60;
  return `${String(m).padStart(2, "0")}:${String(rem).padStart(2, "0")}`;
}

function generateRelayId() {
  const bytes = crypto.getRandomValues(new Uint8Array(4));
  const hex = Array.from(bytes).map(b => b.toString(16).padStart(2, "0")).join("").toUpperCase();
  return `RLY-${hex}`;
}

async function persistPendingRelays() {
  await Vault.setLocal("pendingRelayMessages", pendingRelayMessages);
}

function checkPeerPresence(peerEmail) {
  return new Promise((resolve) => {
    if (!ws || ws.readyState !== WebSocket.OPEN) {
      resolve({ online: false, dnd: false });
      return;
    }
    const normEmail = String(peerEmail || "").trim().toLowerCase();
    const probeId = crypto.randomUUID();
    const timer = setTimeout(() => {
      pendingPresenceProbes.delete(probeId);
      const cached = onlineContacts.get(normEmail);
      if (cached && cached.online && Date.now() - cached.ts < PRESENCE_STALE_MS) {
        resolve({ online: true, dnd: Boolean(cached.dnd) });
      } else {
        resolve({ online: false, dnd: false });
      }
    }, PRESENCE_TIMEOUT_MS);

    pendingPresenceProbes.set(probeId, {
      peerEmail: normEmail,
      resolve,
      timer
    });

    const ok = sendSignal({
      type: "presence-ping",
      to: normEmail,
      from: currentUser.email,
      probeId
    });
    if (!ok) {
      clearTimeout(timer);
      pendingPresenceProbes.delete(probeId);
      resolve({ online: false, dnd: false });
    }
  });
}

async function checkPeerOnline(peerEmail) {
  const res = await checkPeerPresence(peerEmail);
  return res.online;
}

function handlePresencePong(msg) {
  const senderLower = String(msg.from || "").toLowerCase();
  const peerDnd = Boolean(msg.dnd);
  if (senderLower) {
    onlineContacts.set(senderLower, { online: true, dnd: peerDnd, ts: Date.now() });
    renderHistoryChips();
  }

  const probeId = msg.probeId;
  if (probeId && pendingPresenceProbes.has(probeId)) {
    const entry = pendingPresenceProbes.get(probeId);
    clearTimeout(entry.timer);
    pendingPresenceProbes.delete(probeId);
    entry.resolve({ online: true, dnd: peerDnd });
  } else {
    for (const [id, entry] of Array.from(pendingPresenceProbes.entries())) {
      if (entry.peerEmail === senderLower) {
        clearTimeout(entry.timer);
        pendingPresenceProbes.delete(id);
        entry.resolve({ online: true, dnd: peerDnd });
      }
    }
  }

  // Instant Relay delivery on status change: if peer is online and DND is off, send pending relay immediately!
  if (senderLower && pendingRelayMessages.length > 0) {
    if (!peerDnd) {
      offerPendingRelayForRecipient(senderLower).catch(() => {});
    } else {
      pendingRelayMessages
        .filter(r => r.to.toLowerCase() === senderLower)
        .forEach(r => {
          updateRelayCardStatus(r.relayId, `${getDisplayName(r.to)} is in DND — waiting until DND is turned off...`);
        });
    }
  }
}

function getAllKnownContactEmails() {
  const seen = new Set();
  callHistory.forEach(h => { if (h?.email) seen.add(h.email.toLowerCase()); });
  importedContacts.forEach(e => { if (e) seen.add(e.toLowerCase()); });
  Object.keys(nicknames).forEach(e => { if (e) seen.add(e.toLowerCase()); });
  if (currentUser?.email) seen.delete(currentUser.email.toLowerCase());
  return Array.from(seen);
}

function stopSoftPingPoller() {
  if (softPingTimer) {
    clearInterval(softPingTimer);
    softPingTimer = null;
  }
}

function startSoftPingPoller() {
  stopSoftPingPoller();
  softPingTimer = setInterval(() => {
    softPingAllContacts();
  }, SOFT_PING_INTERVAL_MS);
}

function broadcastPresenceStatus() {
  if (!currentUser || !ws || ws.readyState !== WebSocket.OPEN) return;
  const emails = getAllKnownContactEmails();
  const dnd = isDndActive();
  emails.forEach((email) => {
    sendSignal({
      type: "presence-pong",
      to: email,
      from: currentUser.email,
      probeId: null,
      dnd
    });
  });
}

function broadcastPresenceOffline() {
  if (!currentUser || !ws || ws.readyState !== WebSocket.OPEN) return;
  const emails = getAllKnownContactEmails();
  emails.forEach((email) => {
    sendSignal({
      type: "presence-offline",
      to: email,
      from: currentUser.email
    });
  });
}

function softPingAllContacts() {
  if (!currentUser || !ws || ws.readyState !== WebSocket.OPEN) return;
  const emails = getAllKnownContactEmails();
  const now = Date.now();
  for (const [email, info] of onlineContacts.entries()) {
    if (now - info.ts > PRESENCE_STALE_MS) onlineContacts.delete(email);
  }
  emails.forEach((email) => {
    sendSignal({
      type: "presence-ping",
      to: email,
      from: currentUser.email,
      probeId: null
    });
  });
  renderHistoryChips();
}

async function deriveRelayAesKey(privateKey, peerRawPubB64, relayId) {
  const peerPub = await crypto.subtle.importKey(
    "raw",
    fromB64(peerRawPubB64),
    { name: "ECDH", namedCurve: "P-384" },
    false,
    []
  );
  const bits = await crypto.subtle.deriveBits({ name: "ECDH", public: peerPub }, privateKey, 384);
  const hash = await crypto.subtle.digest("SHA-256", new Uint8Array(bits));
  return crypto.subtle.importKey("raw", hash, { name: "AES-GCM" }, false, ["encrypt", "decrypt"]);
}

function renderRelayCard({ relayId, kind, from, fromName, to, createdAt, text, audioB64, audioMime, durationSec, isMe, statusText, statusClass = "" }) {
  const safeId = typeof CSS !== "undefined" && typeof CSS.escape === "function"
    ? CSS.escape(relayId)
    : String(relayId).replace(/"/g, '\"');
  let wrap = document.querySelector(`.msg-wrap[data-relay-id="${safeId}"]`);
  if (!wrap) {
    wrap = document.createElement("div");
    wrap.className = `msg-wrap ${isMe ? "me" : "peer"}`;
    wrap.dataset.relayId = relayId;
    $("chatLog").appendChild(wrap);
  }
  wrap.innerHTML = "";

  const card = document.createElement("div");
  card.className = "relay-card";

  const header = document.createElement("div");
  header.className = "relay-card-header";
  const badge = document.createElement("span");
  badge.textContent = kind === "voice" ? "🎙️ VOICE RELAY" : "📨 TEXT RELAY";
  const idPill = document.createElement("span");
  idPill.className = "relay-id-pill";
  idPill.textContent = relayId;
  header.append(badge, idPill);

  const meta = document.createElement("div");
  meta.className = "relay-meta";
  const whoLabel = isMe
    ? `To: ${getDisplayName(to)}`
    : `From: ${fromName || getDisplayName(from)} (${from})`;
  const tsLabel = createdAt ? formatDateTime(new Date(createdAt)) : "";
  meta.textContent = `${whoLabel} • Created: ${tsLabel}`;

  card.append(header, meta);

  if (text) {
    const body = document.createElement("div");
    body.className = "relay-body-text";
    body.textContent = text;
    card.appendChild(body);
  }
  if (audioB64) {
    const audio = document.createElement("audio");
    audio.className = "relay-audio-player";
    audio.controls = true;
    audio.src = `data:${audioMime || "audio/webm"};base64,${audioB64}`;
    card.appendChild(audio);
  }
  const att = arguments[0]?.attachment;
  if (att && att.name) {
    const fbox = document.createElement("div");
    fbox.className = "relay-file-box";
    const flbl = document.createElement("div");
    flbl.textContent = `📎 Attachment: ${att.name} (${formatBytes(att.size || 0)})`;
    fbox.appendChild(flbl);
    if (!isMe && att.dataB64) {
      const actRow = document.createElement("div");
      actRow.className = "relay-actions-row";
      const accBtn = document.createElement("button");
      accBtn.className = "success icon-btn";
      accBtn.textContent = "Accept File";
      accBtn.onclick = async () => {
        accBtn.disabled = true;
        const bytes = fromB64(att.dataB64);
        const blob = new Blob([bytes], { type: att.type || "application/octet-stream" });
        if (chrome.downloads && typeof chrome.downloads.download === "function") {
          await saveBlobWithChromeDownloads(blob, sanitizeFileName(att.name)).catch(() => {});
        }
        updateRelayCardStatus(relayId, `File "${att.name}" accepted & saved ✓`, "delivered");
      };
      const denBtn = document.createElement("button");
      denBtn.className = "danger icon-btn";
      denBtn.textContent = "Deny File";
      denBtn.onclick = () => {
        updateRelayCardStatus(relayId, `File "${att.name}" declined`, "denied");
      };
      const askBtn = document.createElement("button");
      askBtn.className = "secondary icon-btn";
      askBtn.textContent = "Relay Back Inquiry";
      askBtn.onclick = () => {
        openRelayComposerModal(from);
        if ($("relayTextInput")) {
          $("relayTextInput").value = `Regarding [${relayId}] (${att.name}): please send me details about this file before I accept the download.`;
        }
      };
      actRow.append(accBtn, denBtn, askBtn);
      fbox.appendChild(actRow);
    }
    card.appendChild(fbox);
  }

  const statusEl = document.createElement("div");
  statusEl.className = `relay-status ${statusClass}`.trim();
  statusEl.textContent = statusText || "";
  card.appendChild(statusEl);

  wrap.appendChild(card);
  $("chatLog").scrollTop = $("chatLog").scrollHeight;
  return { wrap, statusEl };
}

function updateRelayCardStatus(relayId, text, statusClass = "") {
  const safeId = typeof CSS !== "undefined" && typeof CSS.escape === "function"
    ? CSS.escape(relayId)
    : String(relayId).replace(/"/g, '\"');
  const wrap = document.querySelector(`.msg-wrap[data-relay-id="${safeId}"]`);
  if (!wrap) return;
  const el = wrap.querySelector(".relay-status");
  if (el) {
    el.className = `relay-status ${statusClass}`.trim();
    el.textContent = text;
  }
}

function stopRelayPoller() {
  if (relayPollTimer) {
    clearInterval(relayPollTimer);
    relayPollTimer = null;
  }
}

function startRelayPoller() {
  stopRelayPoller();
  relayPollTimer = setInterval(() => {
    pollPendingRelays();
  }, RELAY_POLL_INTERVAL_MS);
}

async function offerPendingRelayForRecipient(recipientEmail) {
  if (!currentUser || !ws || ws.readyState !== WebSocket.OPEN) return;
  const targetLower = String(recipientEmail || "").toLowerCase();
  const msgForPeer = pendingRelayMessages.find(
    r => r.to.toLowerCase() === targetLower && !r.offerInFlight
  );
  if (!msgForPeer) return;

  msgForPeer.offerInFlight = true;
  try {
    const kp = await crypto.subtle.generateKey(
      { name: "ECDH", namedCurve: "P-384" },
      true,
      ["deriveBits"]
    );
    outgoingRelayKeyPairs.set(msgForPeer.relayId, kp);
    const rawPub = new Uint8Array(await crypto.subtle.exportKey("raw", kp.publicKey));

    sendSignal({
      type: "relay-offer",
      to: msgForPeer.to,
      from: currentUser.email,
      fromName: currentUser.name || currentUser.email,
      relayId: msgForPeer.relayId,
      relayKind: msgForPeer.kind,
      createdAt: msgForPeer.createdAt,
      durationSec: msgForPeer.durationSec || 0,
      relayEcdhPub: toB64(rawPub)
    });
    updateRelayCardStatus(msgForPeer.relayId, `${getDisplayName(msgForPeer.to)} is online — waiting for them to accept Relay...`);
    addSystemMessage(`Relay [${msgForPeer.relayId}] offered to ${getDisplayName(msgForPeer.to)}.`);

    // Reset offerInFlight after 45s if peer doesn't respond so next poll can retry
    setTimeout(() => {
      if (msgForPeer) msgForPeer.offerInFlight = false;
    }, 45000);
  } catch (err) {
    msgForPeer.offerInFlight = false;
    ErrorLogger.capture("RELAY", `Failed to offer relay ${msgForPeer.relayId}`, err);
  }
}

async function pollPendingRelays() {
  if (!currentUser || !ws || ws.readyState !== WebSocket.OPEN) return;
  if (pendingRelayMessages.length === 0) return;

  const recipients = Array.from(new Set(pendingRelayMessages.map(r => r.to.toLowerCase())));
  for (const recipient of recipients) {
    const msgForPeer = pendingRelayMessages.find(
      r => r.to.toLowerCase() === recipient && !r.offerInFlight
    );
    if (!msgForPeer) continue;

    const presence = await checkPeerPresence(recipient);
    if (!presence.online) continue;
    if (presence.dnd) {
      updateRelayCardStatus(msgForPeer.relayId, `${getDisplayName(msgForPeer.to)} is in DND — waiting until DND is turned off...`);
      continue;
    }

    await offerPendingRelayForRecipient(recipient);
  }
}

function handleIncomingRelayOffer(msg) {
  if (!msg.relayId || !msg.from || !msg.relayEcdhPub) return;
  if (isDndActive()) {
    sendSignal({
      type: "relay-response",
      to: msg.from,
      from: currentUser.email,
      relayId: msg.relayId,
      accepted: false,
      dnd: true
    });
    return;
  }
  showConsentPrompt("relay", msg.from, {
    relayId: msg.relayId,
    relayKind: msg.relayKind || "text",
    createdAt: msg.createdAt,
    fromName: msg.fromName || getDisplayName(msg.from),
    durationSec: msg.durationSec || 0,
    relayEcdhPub: msg.relayEcdhPub
  });
  showToast(`Incoming ${msg.relayKind === "voice" ? "Voice" : "Text"} Relay [${msg.relayId}] from ${getDisplayName(msg.from)}`, 4000);
}

async function acceptIncomingRelayOffer(offer) {
  try {
    const kp = await crypto.subtle.generateKey(
      { name: "ECDH", namedCurve: "P-384" },
      true,
      ["deriveBits"]
    );
    const aesKey = await deriveRelayAesKey(kp.privateKey, offer.relayEcdhPub, offer.relayId);
    const rawPub = new Uint8Array(await crypto.subtle.exportKey("raw", kp.publicKey));
    incomingRelayKeys.set(offer.relayId, { aesKey, meta: offer });

    sendSignal({
      type: "relay-response",
      to: offer.from,
      from: currentUser.email,
      relayId: offer.relayId,
      accepted: true,
      relayEcdhPub: toB64(rawPub)
    });
    addSystemMessage(`Accepted Relay [${offer.relayId}] from ${getDisplayName(offer.from)} — receiving encrypted payload...`);
  } catch (err) {
    ErrorLogger.capture("RELAY", `Failed to accept relay ${offer.relayId}`, err);
    addSystemMessage(`Relay accept error: ${err.message}`);
  }
}

async function handleIncomingRelayResponse(msg) {
  const idx = pendingRelayMessages.findIndex(r => r.relayId === msg.relayId);
  if (idx < 0) return;
  const item = pendingRelayMessages[idx];

  if (!msg.accepted) {
    if (msg.dnd) {
      item.offerInFlight = false;
      outgoingRelayKeyPairs.delete(msg.relayId);
      updateRelayCardStatus(msg.relayId, `${getDisplayName(item.to)} is in DND — queued until DND is turned off.`);
      return;
    }
    pendingRelayMessages.splice(idx, 1);
    outgoingRelayKeyPairs.delete(msg.relayId);
    await persistPendingRelays();
    const deniedMsg = "User is not accepting Relay messages at the moment";
    updateRelayCardStatus(msg.relayId, deniedMsg, "denied");
    addSystemMessage(`[${msg.relayId}] ${deniedMsg}`);
    showToast(deniedMsg, 4000);
    return;
  }

  // Accepted — encrypt and send payload!
  try {
    const kp = outgoingRelayKeyPairs.get(msg.relayId);
    if (!kp || !msg.relayEcdhPub) throw new Error("Missing ephemeral relay keypair.");
    const aesKey = await deriveRelayAesKey(kp.privateKey, msg.relayEcdhPub, msg.relayId);
    const iv = crypto.getRandomValues(new Uint8Array(12));
    const plain = encUtf8.encode(JSON.stringify({
      kind: item.kind,
      text: item.text || "",
      audioB64: item.audioB64 || null,
      audioMime: item.audioMime || "audio/webm",
      durationSec: item.durationSec || 0,
      attachment: item.attachment ? {
        name: item.attachment.name,
        size: item.attachment.size,
        type: item.attachment.type,
        dataB64: item.attachment.dataB64
      } : null,
      passHash: item.passHash || null
    }));
    const ct = new Uint8Array(
      await crypto.subtle.encrypt(
        { name: "AES-GCM", iv, additionalData: encUtf8.encode(`SC-RELAY-${msg.relayId}`) },
        aesKey,
        plain
      )
    );

    sendSignal({
      type: "relay-payload",
      to: item.to,
      from: currentUser.email,
      relayId: msg.relayId,
      iv: toB64(iv),
      ct: toB64(ct)
    });
    updateRelayCardStatus(msg.relayId, "Encrypted Relay sent — awaiting delivery confirmation...");
  } catch (err) {
    item.offerInFlight = false;
    ErrorLogger.capture("RELAY", `Failed to encrypt/send relay payload ${msg.relayId}`, err);
    updateRelayCardStatus(msg.relayId, `Relay send failed: ${err.message}`, "denied");
  }
}

async function handleIncomingRelayPayload(msg) {
  const entry = incomingRelayKeys.get(msg.relayId);
  if (!entry) return;
  incomingRelayKeys.delete(msg.relayId);
  const { aesKey, meta } = entry;

  try {
    const plain = await crypto.subtle.decrypt(
      { name: "AES-GCM", iv: fromB64(msg.iv), additionalData: encUtf8.encode(`SC-RELAY-${msg.relayId}`) },
      aesKey,
      fromB64(msg.ct)
    );
    const body = JSON.parse(decUtf8.decode(plain));

    try {
      const inbox = (await Vault.getLocal("relayInbox", [])) || [];
      inbox.unshift({
        relayId: meta.relayId,
        kind: body.kind || meta.relayKind,
        from: meta.from,
        fromName: meta.fromName,
        createdAt: meta.createdAt,
        text: body.text || "",
        audioB64: body.audioB64 || null,
        audioMime: body.audioMime || "audio/webm",
        durationSec: body.durationSec || 0,
        attachment: body.attachment || null,
        read: false
      });
      await Vault.setLocal("relayInbox", inbox.slice(0, 200));
    } catch {}
    if (body.passHash) {
      renderSealedEnvelopeCard({
        id: meta.relayId,
        sender: meta.fromName || meta.from,
        passHash: body.passHash,
        payload: {
          kind: "relay",
          relayId: meta.relayId,
          relayKind: body.kind || meta.relayKind,
          from: meta.from,
          fromName: meta.fromName,
          to: currentUser.email,
          createdAt: meta.createdAt,
          text: body.text,
          audioB64: body.audioB64,
          audioMime: body.audioMime,
          durationSec: body.durationSec,
          attachment: body.attachment || null
        }
      });
    } else {
      renderRelayCard({
        relayId: meta.relayId,
        kind: body.kind || meta.relayKind,
        from: meta.from,
        fromName: meta.fromName,
        to: currentUser.email,
        createdAt: meta.createdAt,
        text: body.text,
        audioB64: body.audioB64,
        audioMime: body.audioMime,
        durationSec: body.durationSec,
        attachment: body.attachment || null,
        isMe: false,
        statusText: "Received & Archived ✓",
        statusClass: "delivered"
      });
    }

    // Automatically archive into the user's encrypted Google Drive Session Vault
    const now = new Date();
    const archiveRecord = {
      sessionId: meta.relayId,
      ownerEmail: currentUser.email,
      peerEmail: meta.from.toLowerCase(),
      peerName: meta.fromName || getDisplayName(meta.from),
      mode: body.kind === "voice" ? "Voice Relay" : "Text Relay",
      cryptoSuite: "ECDH-P384 + AES-256-GCM (Relay)",
      fingerprint: meta.relayId,
      startIso: meta.createdAt || now.toISOString(),
      startTime: formatDateTime(new Date(meta.createdAt || now.toISOString())),
      endIso: now.toISOString(),
      endTime: formatDateTime(now),
      messages: [
        {
          id: meta.relayId,
          sender: meta.fromName || meta.from,
          isMe: false,
          text: body.kind === "voice"
            ? `[Voice Relay ${formatDuration(body.durationSec || 0)}]`
            : body.text,
          ts: formatDateTime(new Date(meta.createdAt || now.toISOString()))
        }
      ],
      files: body.kind === "voice"
        ? [{ direction: "voice-relay", summary: `Voicemail (${formatDuration(body.durationSec || 0)})`, ts: formatDateTime(now) }]
        : [],
      events: [{ ts: formatDateTime(now), text: `Encrypted Relay [${meta.relayId}] accepted & archived` }]
    };
    Vault.saveSessionEncrypted(currentUser.email, archiveRecord).catch(() => {});

    sendSignal({
      type: "relay-delivered",
      to: meta.from,
      from: currentUser.email,
      relayId: meta.relayId
    });
    addSystemMessage(`Relay [${meta.relayId}] received from ${getDisplayName(meta.from)} and archived.`);
  } catch (err) {
    ErrorLogger.capture("RELAY", `Failed to decrypt relay ${msg.relayId}`, err);
    addSystemMessage(`Failed to decrypt Relay [${msg.relayId}].`);
  }
}

async function handleIncomingRelayDelivered(msg) {
  const idx = pendingRelayMessages.findIndex(r => r.relayId === msg.relayId);
  if (idx >= 0) {
    pendingRelayMessages.splice(idx, 1);
    await persistPendingRelays();
  }
  outgoingRelayKeyPairs.delete(msg.relayId);
  updateRelayCardStatus(msg.relayId, "Accepted, delivered & archived ✓", "delivered");
  addSystemMessage(`Relay [${msg.relayId}] delivered to ${getDisplayName(msg.from)}.`);
  showToast(`Relay [${msg.relayId}] delivered!`);
}

// --- Relay Composer Modal UI ---
function stopRelayVoiceRecording() {
  if (relayRecTimerId) {
    clearInterval(relayRecTimerId);
    relayRecTimerId = null;
  }
  if (relayMediaRecorder && relayMediaRecorder.state !== "inactive") {
    try { relayMediaRecorder.stop(); } catch {}
  }
  $("relayRecordBtn").classList.remove("hidden");
  $("relayStopRecBtn").classList.add("hidden");
}

function setRelayComposerTab(mode) {
  relayComposerMode = mode;
  if (mode === "text") {
    $("relayTabTextBtn").classList.add("active");
    $("relayTabVoiceBtn").classList.remove("active");
  } else {
    $("relayTabVoiceBtn").classList.add("active");
    $("relayTabTextBtn").classList.remove("active");
  }
  $("relayTextPane").classList.remove("hidden");
  $("relayVoicePane").classList.remove("hidden");
  $("relayComposerError").classList.add("hidden");
}

if ($("relayAttachBtn") && $("relayFileInput")) {
  $("relayAttachBtn").addEventListener("click", () => {
    $("relayFileInput").value = "";
    $("relayFileInput").click();
  });
  $("relayFileInput").addEventListener("change", async (e) => {
    const f = e.target.files && e.target.files[0];
    if (!f) {
      relayAttachedFile = null;
      if ($("relayAttachmentLabel")) $("relayAttachmentLabel").textContent = "No file attached";
      return;
    }
    if (f.size > 25 * 1024 * 1024) {
      relayAttachedFile = null;
      if ($("relayAttachmentLabel")) $("relayAttachmentLabel").textContent = "File too large (>25 MB for Relay queue)";
      return;
    }
    const buf = new Uint8Array(await f.arrayBuffer());
    relayAttachedFile = {
      name: sanitizeFileName(f.name),
      size: f.size,
      type: f.type || "application/octet-stream",
      dataB64: toB64(buf)
    };
    if ($("relayAttachmentLabel")) {
      $("relayAttachmentLabel").textContent = `${relayAttachedFile.name} (${formatBytes(relayAttachedFile.size)})`;
    }
  });
}

function openRelayComposerModal(peerEmail, opts = {}) {
  relayComposerTargetEmail = peerEmail;
  relayRecordedAudioB64 = null;
  relayRecordedDurationSec = 0;
  relayAttachedFile = null;
  if ($("relayFileInput")) $("relayFileInput").value = "";
  if ($("relayAttachmentLabel")) $("relayAttachmentLabel").textContent = "No file attached";
  $("relayTextInput").value = "";
  $("relayRecTimer").textContent = "00:00";
  $("relayVoicePreview").classList.add("hidden");
  $("relayVoicePreview").src = "";
  $("relayComposerError").classList.add("hidden");
  $("relayComposerSubtitle").textContent = opts.missed
    ? `${getDisplayName(peerEmail)} did not answer within 30 seconds (may be away from their desk). Send a Voice or Text Relay message — they will be prompted to accept it.`
    : opts.dnd
    ? `${getDisplayName(peerEmail)} is currently in Do Not Disturb (DND) mode. Queue a Voicemail or Text message — it will wait and deliver once DND is turned off and they accept.`
    : `${getDisplayName(peerEmail)} is not connected right now. Create a Text or Voice message (voicemail) — Secure Comm will check every 1 minute and deliver it once they log in and accept.`;
  setRelayComposerTab("text");
  $("relayComposerModal").classList.remove("hidden");
  setTimeout(() => $("relayTextInput").focus(), 40);
}

function closeRelayComposerModal() {
  stopRelayVoiceRecording();
  relayComposerTargetEmail = null;
  $("relayComposerModal").classList.add("hidden");
}

$("relayTabTextBtn").addEventListener("click", () => setRelayComposerTab("text"));
$("relayTabVoiceBtn").addEventListener("click", () => setRelayComposerTab("voice"));
$("cancelRelayComposerBtn").addEventListener("click", closeRelayComposerModal);

$("relayRecordBtn").addEventListener("click", async () => {
  $("relayComposerError").classList.add("hidden");
  try {
    const stream = await navigator.mediaDevices.getUserMedia({ audio: true, video: false });
    const mime = MediaRecorder.isTypeSupported("audio/webm;codecs=opus")
      ? "audio/webm;codecs=opus"
      : "audio/webm";
    relayRecordedAudioMime = mime;
    relayRecChunks = [];
    relayRecordedAudioB64 = null;
    $("relayVoicePreview").classList.add("hidden");

    const recorder = new MediaRecorder(stream, { mimeType: mime });
    relayMediaRecorder = recorder;
    recorder.ondataavailable = (ev) => {
      if (ev.data && ev.data.size > 0) relayRecChunks.push(ev.data);
    };
    recorder.onstop = async () => {
      stream.getTracks().forEach(t => t.stop());
      const blob = new Blob(relayRecChunks, { type: relayRecordedAudioMime });
      const buf = new Uint8Array(await blob.arrayBuffer());
      relayRecordedAudioB64 = toB64(buf);
      $("relayVoicePreview").src = `data:${relayRecordedAudioMime};base64,${relayRecordedAudioB64}`;
      $("relayVoicePreview").classList.remove("hidden");
    };

    relayRecStartTs = Date.now();
    $("relayRecTimer").textContent = "00:00";
    $("relayRecordBtn").classList.add("hidden");
    $("relayStopRecBtn").classList.remove("hidden");
    recorder.start();

    relayRecTimerId = setInterval(() => {
      const elapsed = Math.floor((Date.now() - relayRecStartTs) / 1000);
      relayRecordedDurationSec = elapsed;
      $("relayRecTimer").textContent = formatDuration(elapsed);
      if (elapsed >= RELAY_MAX_VOICE_SEC) {
        stopRelayVoiceRecording();
      }
    }, 250);
  } catch (err) {
    $("relayComposerError").textContent = "Microphone access failed: " + err.message;
    $("relayComposerError").classList.remove("hidden");
  }
});

$("relayStopRecBtn").addEventListener("click", stopRelayVoiceRecording);

$("queueRelaySendBtn").addEventListener("click", async () => {
  const errEl = $("relayComposerError");
  errEl.classList.add("hidden");
  if (!relayComposerTargetEmail) return;

  const text = ($("relayTextInput")?.value || "").trim();
  if (relayMediaRecorder && relayMediaRecorder.state === "recording") {
    errEl.textContent = "Click Stop before queueing your voice message.";
    errEl.classList.remove("hidden");
    return;
  }
  const hasAudio = Boolean(relayRecordedAudioB64);
  const hasFile = Boolean(relayAttachedFile && relayAttachedFile.dataB64);
  if (!text && !hasAudio && !hasFile) {
    errEl.textContent = "Enter a message, record voice, or attach a file before queueing.";
    errEl.classList.remove("hidden");
    return;
  }
  const relayId = generateRelayId();
  const createdAt = new Date().toISOString();
  const rawPasscode = ($("relayPasscodeInput")?.value || "").trim();
  const passHash = rawPasscode ? await sha256Text(rawPasscode) : null;
  const item = {
    relayId,
    to: relayComposerTargetEmail,
    from: currentUser.email,
    fromName: currentUser.name || currentUser.email,
    kind: hasFile ? "file-relay" : (hasAudio ? "voice" : "text"),
    text,
    audioB64: hasAudio ? relayRecordedAudioB64 : null,
    audioMime: relayRecordedAudioMime,
    durationSec: hasAudio ? (relayRecordedDurationSec || 1) : 0,
    attachment: hasFile ? { ...relayAttachedFile } : null,
    createdAt,
    passHash,
    offerInFlight: false
  };
  pendingRelayMessages.push(item);
  await persistPendingRelays();
  renderRelayCard({
    ...item,
    isMe: true,
    statusText: `Pending — checking every 1 min for ${getDisplayName(item.to)}...`
  });
  startRelayPoller();
  addSystemMessage(`Relay [${relayId}] queued for ${getDisplayName(item.to)}.`);
  const grpTarget = getSelectedGroup();
  if (grpTarget && Array.isArray(grpTarget.members)) {
    for (const member of grpTarget.members) {
      if (!member || member.toLowerCase() === relayComposerTargetEmail.toLowerCase()) continue;
      if (currentUser && member.toLowerCase() === currentUser.email.toLowerCase()) continue;
      const memberRelayId = generateRelayId();
      const memberItem = { ...item, relayId: memberRelayId, to: member, offerInFlight: false };
      pendingRelayMessages.push(memberItem);
      const mpInfo = onlineContacts.get(member.toLowerCase());
      if (mpInfo && mpInfo.online && !mpInfo.dnd && Date.now() - mpInfo.ts < PRESENCE_STALE_MS) {
        offerPendingRelayForRecipient(member).catch(() => {});
      }
    }
    await persistPendingRelays();
  }
  closeRelayComposerModal();
  showToast(`Relay [${relayId}] queued!`);
  const pInfo = onlineContacts.get(item.to.toLowerCase());
  if (pInfo && pInfo.online && !pInfo.dnd && Date.now() - pInfo.ts < PRESENCE_STALE_MS) {
    offerPendingRelayForRecipient(item.to).catch(() => {});
  }
});

// --- Do Not Disturb (DND) Mode (On/Off + 60-Minute Auto-Disable) ---
function isDndActive() {
  return dndUntil > Date.now();
}

function updateDndUI() {
  const btn = $("dndBtn");
  if (!btn) return;
  if (isDndActive()) {
    const minsLeft = Math.max(1, Math.ceil((dndUntil - Date.now()) / 60000));
    btn.classList.add("dnd-active");
    btn.textContent = `DND (${minsLeft}m)`;
    btn.title = `Do Not Disturb ON — auto-disables in ${minsLeft} min. Click to turn off.`;
  } else {
    btn.classList.remove("dnd-active");
    btn.textContent = "DND";
    btn.title = "Turn on Do Not Disturb (blocks calls & connects for 60 min)";
  }
}

function disableDnd(silent = false) {
  dndUntil = 0;
  if (dndAutoDisableTimer) {
    clearInterval(dndAutoDisableTimer);
    dndAutoDisableTimer = null;
  }
  Vault.removeLocal("dndUntil").catch(() => {});
  updateDndUI();
  broadcastPresenceStatus();
  if (!silent) {
    addSystemMessage("Do Not Disturb disabled. You can now receive calls and connections.");
    showToast("Do Not Disturb turned off.");
  }
}

function enableDndUntil(untilTs, silent = false) {
  dndUntil = untilTs;
  if (dndAutoDisableTimer) {
    clearInterval(dndAutoDisableTimer);
    dndAutoDisableTimer = null;
  }
  Vault.setLocal("dndUntil", dndUntil).catch(() => {});
  updateDndUI();
  broadcastPresenceStatus();

  dndAutoDisableTimer = setInterval(() => {
    if (!isDndActive()) {
      disableDnd(false);
    } else {
      updateDndUI();
    }
  }, 15000);

  if (!silent) {
    addSystemMessage("Do Not Disturb enabled. Incoming calls & connections are blocked; unless turned off, DND will automatically disable in 60 minutes.");
    showToast("DND ON — auto-disables in 60 min unless turned off.", 4500);
  }
}

$("dndBtn").addEventListener("click", () => {
  if (isDndActive()) {
    disableDnd(false);
  } else {
    enableDndUntil(Date.now() + DND_DURATION_MS, false);
  }
});


// --- 10-Second Connection/Call Request Timeout & Missed Call Notice ---
function clearOutgoingRequestTimer() {
  stopRingBeepLoop();
  if (pendingOutgoingRequest && pendingOutgoingRequest.timer) {
    clearTimeout(pendingOutgoingRequest.timer);
  }
  pendingOutgoingRequest = null;
}

function clearIncomingConsentTimer() {
  if (incomingConsentTimer) {
    clearTimeout(incomingConsentTimer);
    incomingConsentTimer = null;
  }
}

function startOutgoingRequestTimer(peerEmail, reqType, sentAt, viaDc = false) {
  startRingBeepLoop();
  clearOutgoingRequestTimer();
  startRingBeepLoop();
  const timer = setTimeout(async () => {
    const req = pendingOutgoingRequest;
    pendingOutgoingRequest = null;
    if (!req) return;
    const payload = {
      type: "request-timeout",
      to: req.peerEmail,
      from: currentUser?.email,
      reqType: req.reqType,
      sentAt: req.sentAt
    };
    if (viaDc) {
      await sendCallControl(payload);
    } else {
      sendSignal(payload);
    }
    const label = getDisplayName(req.peerEmail);
    addSystemMessage(`${label} did not respond within 30s — prompting for Voice/Text Relay.`);
    showToast(`${label} did not answer — leave a Voice or Text Relay message.`, 4000);
    openRelayComposerModal(req.peerEmail, { missed: true, reqType: req.reqType });
  }, REQUEST_TIMEOUT_MS);

  pendingOutgoingRequest = { peerEmail, reqType, sentAt, timer };
}

function renderMissedCallCard(fromEmail, reqType, sentAt) {
  const wrap = document.createElement("div");
  wrap.className = "msg-wrap peer";

  const card = document.createElement("div");
  card.className = "missed-card";

  const title = document.createElement("div");
  title.className = "missed-card-title";
  title.textContent = reqType === "connect" ? "📵 Missed Connection Request" : "📵 Missed Call";

  const meta = document.createElement("div");
  meta.className = "missed-card-meta";
  const display = getDisplayName(fromEmail);
  meta.textContent = display.toLowerCase() !== fromEmail.toLowerCase()
    ? `From: ${display} (${fromEmail})`
    : `From: ${fromEmail}`;

  const timeEl = document.createElement("div");
  timeEl.className = "missed-card-time";
  timeEl.textContent = `Date/Time: ${formatDateTime(new Date(sentAt || Date.now()))}`;

  card.append(title, meta, timeEl);
  wrap.appendChild(card);
  $("chatLog").appendChild(wrap);
  $("chatLog").scrollTop = $("chatLog").scrollHeight;
}

function dismissMissedIncomingConsent(fromEmail, reqType, sentAt) {
  clearIncomingConsentTimer();
  const isMatchingConsent =
    pendingConsent &&
    (pendingConsent.type === "connect" || pendingConsent.type === "audio") &&
    String(pendingConsent.from || "").toLowerCase() === String(fromEmail || "").toLowerCase();

  if (!isMatchingConsent) return;

  pendingConsent = null;
  $("consentBanner").classList.add("hidden");

  const tsStr = formatDateTime(new Date(sentAt || Date.now()));
  const kindText = reqType === "connect" ? "connection request" : "call";
  renderMissedCallCard(fromEmail, reqType, sentAt);
  addSystemMessage(`Missed ${kindText} from ${getDisplayName(fromEmail)} on ${tsStr}.`);
  if (activeGroupCallId && confirm(`Missed group call from ${getDisplayName(fromEmail)}. Join active call now?`)) {
    $("peerEmailInput").value = fromEmail;
    requestAudioCall();
  } else {
    showToast(`Missed ${kindText} from ${getDisplayName(fromEmail)}`, 4000);
  }
}


// --- Non-Gmail / Any-Email 2FA Authentication (Device Biometrics, Phone Passkey, Email Code) ---
function isValidEmailAddress(email) {
  return /^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(String(email || "").trim());
}

function getValidatedNonGmailEmail() {
  const email = ($("nonGmailEmailInput")?.value || "").trim().toLowerCase();
  if (!isValidEmailAddress(email)) {
    $("authStatus").textContent = "Enter a valid email address first (e.g. you@domain.com).";
    $("nonGmailEmailInput")?.focus();
    return null;
  }
  return email;
}

async function saveNonGmailAccountToHistory(email, authMethod, methodType) {
  const lower = String(email || "").trim().toLowerCase();
  if (!lower) return;
  nonGmailAccountHistory = nonGmailAccountHistory.filter(
    (item) => String(item.email || "").toLowerCase() !== lower
  );
  nonGmailAccountHistory.unshift({
    email: lower,
    authMethod,
    methodType,
    lastLogin: new Date().toISOString()
  });
  nonGmailAccountHistory = nonGmailAccountHistory.slice(0, 10);
  await Vault.setLocal("nonGmailAccountHistory", nonGmailAccountHistory);
  renderNonGmailHistory();
}

function getMethodIcon(methodType) {
  if (methodType === "platform") return "🔐";
  if (methodType === "cross-platform") return "📱";
  return "✉";
}

function renderNonGmailHistory() {
  const section = $("nonGmailHistorySection");
  const list = $("nonGmailHistoryList");
  if (!section || !list) return;
  list.innerHTML = "";

  if (!Array.isArray(nonGmailAccountHistory) || nonGmailAccountHistory.length === 0) {
    section.classList.add("hidden");
    return;
  }

  section.classList.remove("hidden");
  nonGmailAccountHistory.forEach((entry) => {
    const chip = document.createElement("div");
    chip.className = "ng-account-chip";
    chip.title = `Click to sign in as ${entry.email} via ${entry.authMethod}`;

    const info = document.createElement("div");
    info.className = "ng-account-info";

    const emailEl = document.createElement("span");
    emailEl.className = "ng-account-email";
    emailEl.textContent = entry.email;

    const methodEl = document.createElement("span");
    methodEl.className = "ng-account-method";
    methodEl.textContent = `${getMethodIcon(entry.methodType)} ${entry.authMethod}`;

    info.append(emailEl, methodEl);

    const removeBtn = document.createElement("button");
    removeBtn.className = "ng-account-remove";
    removeBtn.type = "button";
    removeBtn.innerHTML = "&times;";
    removeBtn.title = `Remove ${entry.email} from saved login history`;
    removeBtn.onclick = async (e) => {
      e.stopPropagation();
      nonGmailAccountHistory = nonGmailAccountHistory.filter(
        (item) => item.email.toLowerCase() !== entry.email.toLowerCase()
      );
      await Vault.setLocal("nonGmailAccountHistory", nonGmailAccountHistory);
      renderNonGmailHistory();
    };

    chip.onclick = async () => {
      $("nonGmailEmailInput").value = entry.email;
      if (entry.methodType === "platform") {
        await runWebAuthn2fa(entry.email, "platform", "Desktop/Laptop Biometrics");
      } else if (entry.methodType === "cross-platform") {
        await runWebAuthn2fa(entry.email, "cross-platform", "Phone Biometrics / Passkey");
      } else {
        await requestEmailOtpFor(entry.email);
      }
    };

    chip.append(info, removeBtn);
    list.appendChild(chip);
  });
}

async function completeNonGmail2faLogin(email, methodLabel, methodType = "email-otp") {
  await storageReadyPromise;
  await saveNonGmailAccountToHistory(email, methodLabel, methodType);
  currentUser = {
    email,
    name: email.split("@")[0],
    authType: "non-gmail-2fa",
    authMethod: methodLabel,
    methodType,
    sessionToken: crypto.randomUUID(),
    authenticatedAt: new Date().toISOString()
  };
  pendingEmailOtp = null;
  $("emailOtpVerifyBox").classList.add("hidden");
  $("emailOtpInput").value = "";
  await Vault.setLocal("savedUser", currentUser);
  await Vault.setLocal("savedServerUrl", $("serverUrl").value.trim());
  enterApp();
  addSystemMessage(`Authenticated via ${methodLabel} (session active until Sign Out).`);
}

async function runWebAuthn2fa(email, attachmentMode, label) {
  $("authStatus").textContent = `Waiting for ${label} verification...`;
  const credStorageKey = `webauthn2fa_${attachmentMode}_${email}`;
  const existingCred = await Vault.getLocal(credStorageKey, null);

  try {
    if (existingCred && Array.isArray(existingCred) && existingCred.length > 0) {
      await navigator.credentials.get({
        publicKey: {
          challenge: crypto.getRandomValues(new Uint8Array(32)),
          allowCredentials: [{ type: "public-key", id: new Uint8Array(existingCred) }],
          userVerification: "required"
        }
      });
    } else {
      const authSelection = { userVerification: "required" };
      if (attachmentMode === "platform") {
        authSelection.authenticatorAttachment = "platform";
      } else if (attachmentMode === "cross-platform") {
        authSelection.authenticatorAttachment = "cross-platform";
      }
      const cred = await navigator.credentials.create({
        publicKey: {
          challenge: crypto.getRandomValues(new Uint8Array(32)),
          rp: { name: "Secure Comm 2FA" },
          user: {
            id: encUtf8.encode(email),
            name: email,
            displayName: email
          },
          pubKeyCredParams: [
            { type: "public-key", alg: -7 },
            { type: "public-key", alg: -257 }
          ],
          authenticatorSelection: authSelection
        }
      });
      await Vault.setLocal(credStorageKey, Array.from(new Uint8Array(cred.rawId)));
    }
    await completeNonGmail2faLogin(email, label, attachmentMode);
  } catch (err) {
    $("authStatus").textContent = `${label} verification failed: ${err.message}`;
  }
}

$("authDeviceBioBtn").addEventListener("click", async () => {
  const email = getValidatedNonGmailEmail();
  if (!email) return;
  await runWebAuthn2fa(email, "platform", "Desktop/Laptop Biometrics");
});

$("authPhonePasskeyBtn").addEventListener("click", async () => {
  const email = getValidatedNonGmailEmail();
  if (!email) return;
  await runWebAuthn2fa(email, "cross-platform", "Phone Biometrics / Passkey");
});

async function requestEmailOtpFor(email) {
  const digits = new Uint32Array(1);
  crypto.getRandomValues(digits);
  const localCode = String(100000 + (digits[0] % 900000));
  const expiresAt = Date.now() + 5 * 60 * 1000; // 5 minutes

  $("emailOtpInput").value = "";
  $("emailOtpVerifyBox").classList.remove("hidden");

  if (AUTH_OTP_ENDPOINT) {
    $("authStatus").textContent = `Sending 6-digit verification code to ${email}...`;
    try {
      const res = await fetch(AUTH_OTP_ENDPOINT, {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ action: "send", email })
      });
      if (!res.ok) throw new Error(`HTTP ${res.status}`);
      pendingEmailOtp = { email, code: null, expiresAt, remoteVerified: true };
      $("emailOtpHint").textContent = `Verification code sent to ${email} (expires in 5 min).`;
      $("authStatus").textContent = "Enter the 6-digit code sent to your email.";
      $("emailOtpInput").focus();
      return;
    } catch (err) {
      ErrorLogger.warn("AUTH", "AUTH_OTP_ENDPOINT send failed, falling back to local code", err);
    }
  }

  // Fallback when AUTH_OTP_ENDPOINT is not configured on backend yet
  pendingEmailOtp = { email, code: localCode, expiresAt, remoteVerified: false };
  $("emailOtpHint").textContent = `One-time code for ${email}: ${localCode} (configure AUTH_OTP_ENDPOINT in config.js to deliver via email).`;
  $("authStatus").textContent = "Enter the 6-digit verification code to sign in.";
  $("emailOtpInput").focus();
}

$("authEmailCodeBtn").addEventListener("click", async () => {
  const email = getValidatedNonGmailEmail();
  if (!email) return;
  await requestEmailOtpFor(email);
});

async function submitEmailOtpVerification() {
  if (!pendingEmailOtp) {
    $("authStatus").textContent = "Request an Email Verification Code first.";
    return;
  }
  if (Date.now() > pendingEmailOtp.expiresAt) {
    pendingEmailOtp = null;
    $("authStatus").textContent = "Verification code expired. Request a new code.";
    return;
  }
  const entered = ($("emailOtpInput").value || "").trim();
  if (!/^\d{6}$/.test(entered)) {
    $("authStatus").textContent = "Enter the 6-digit numeric code.";
    return;
  }

  if (pendingEmailOtp.remoteVerified && AUTH_OTP_ENDPOINT) {
    $("authStatus").textContent = "Verifying code...";
    try {
      const res = await fetch(AUTH_OTP_ENDPOINT, {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ action: "verify", email: pendingEmailOtp.email, code: entered })
      });
      const data = await res.json().catch(() => ({}));
      if (!res.ok || !data.ok) throw new Error(data.error || "Invalid verification code");
      await completeNonGmail2faLogin(pendingEmailOtp.email, "Email Verification Code (2FA)", "email-otp");
    } catch (err) {
      $("authStatus").textContent = "Verification failed: " + err.message;
    }
    return;
  }

  if (entered !== pendingEmailOtp.code) {
    $("authStatus").textContent = "Incorrect verification code. Try again.";
    return;
  }
  await completeNonGmail2faLogin(pendingEmailOtp.email, "Email Verification Code (2FA)", "email-otp");
}

$("verifyEmailOtpBtn").addEventListener("click", submitEmailOtpVerification);
$("emailOtpInput").addEventListener("keydown", (e) => {
  if (e.key === "Enter") submitEmailOtpVerification();
});


// --- Disconnect Confirmation Modal (Distinguishes End A/V Call vs. Terminate Connection) ---
$("cancelDisconnectBtn").addEventListener("click", () => {
  $("disconnectConfirmModal").classList.add("hidden");
});

$("endCallOnlyFromModalBtn").addEventListener("click", async () => {
  $("disconnectConfirmModal").classList.add("hidden");
  await endActiveCallMedia(true);
});

$("confirmDisconnectBtn").addEventListener("click", async () => {
  $("disconnectConfirmModal").classList.add("hidden");
  if (getSelectedGroup() && getConferenceRecipients().length > 0) {
    await terminateGroupConnectionWithAck();
    return;
  }
  const meLower = (currentUser?.email || "").toLowerCase();
  const targets = new Set(Array.from(activeGroupCallParticipants));
  const grp = getSelectedGroup();
  if (grp && Array.isArray(grp.members)) grp.members.forEach(m => targets.add(String(m).toLowerCase()));
  for (const member of targets) {
    if (!member || member === meLower) continue;
    sendSignal({ type: "conference-leave", to: member, from: currentUser?.email, deviceId: myDeviceId, groupId: grp?.id || activeGroupRosterGroupId });
  }
  callTerminatedState = true;
  clearGroupCallStateHard();
  await terminateAllConnections(false, true);
  addSystemMessage("You disconnected from the call (other members remain connected).");
});

// --- On-Demand Mic/Cam Permission Check & Prompt When Initiating Calls ---
let pendingMediaPermAction = null; // { kind: "audio"|"video", onGranted: fn }

async function isMediaPermissionEnabled(kind) {
  const localFlag = kind === "audio" ? permState.micAllowed : permState.camAllowed;
  if (!localFlag) return false;
  try {
    if (navigator.permissions && typeof navigator.permissions.query === "function") {
      const permName = kind === "audio" ? "microphone" : "camera";
      const status = await navigator.permissions.query({ name: permName });
      if (status && status.state === "denied") {
        if (kind === "audio") permState.micAllowed = false;
        else permState.camAllowed = false;
        await Vault.setLocal("permState", permState).catch(() => {});
        refreshPermModalUI();
        return false;
      }
      if (status && status.state === "prompt") {
        return false;
      }
    }
  } catch {
    // Older browsers or unsupported permission names fall back to saved permState
  }
  return true;
}

function openMediaPermPrompt(kind, onGranted) {
  pendingMediaPermAction = { kind, onGranted };
  const isAudio = kind === "audio";
  $("mediaPermPromptTitle").textContent = isAudio ? "Enable Microphone Access" : "Enable Camera Access";
  $("mediaPermPromptText").textContent = isAudio
    ? "Microphone permission is not enabled. Enable your microphone now to initiate the call?"
    : "Camera permission is not enabled. Enable your camera now to request video?";
  $("mediaPermPromptError").classList.add("hidden");
  $("mediaPermPromptError").textContent = "";
  $("confirmMediaPermPromptBtn").disabled = false;
  $("confirmMediaPermPromptBtn").textContent = "Enable & Continue";
  $("mediaPermPromptModal").classList.remove("hidden");
}

$("cancelMediaPermPromptBtn").addEventListener("click", () => {
  pendingMediaPermAction = null;
  $("mediaPermPromptModal").classList.add("hidden");
});

$("confirmMediaPermPromptBtn").addEventListener("click", async () => {
  const action = pendingMediaPermAction;
  if (!action) return;
  const isAudio = action.kind === "audio";
  const btn = $("confirmMediaPermPromptBtn");
  const errEl = $("mediaPermPromptError");
  errEl.classList.add("hidden");
  btn.disabled = true;
  btn.textContent = "Requesting...";

  try {
    const constraints = isAudio ? { audio: true, video: false } : { video: true, audio: false };
    const stream = await navigator.mediaDevices.getUserMedia(constraints);
    stream.getTracks().forEach(t => t.stop());
    if (isAudio) permState.micAllowed = true;
    else permState.camAllowed = true;
    await Vault.setLocal("permState", permState);
    refreshPermModalUI();
    pendingMediaPermAction = null;
    $("mediaPermPromptModal").classList.add("hidden");
    if (typeof action.onGranted === "function") {
      action.onGranted();
    }
  } catch (err) {
    btn.disabled = false;
    btn.textContent = "Enable & Continue";
    errEl.textContent = `Could not enable ${isAudio ? "microphone" : "camera"} in side panel (${err?.name || "denied"}). Opening permissions page...`;
    errEl.classList.remove("hidden");
    chrome.tabs.create({ url: chrome.runtime.getURL("permissions.html") });
  }
});


function renderMyDevicesBar() {
  const bar = $("myDevicesBar");
  const chips = $("myDevicesChips");
  const badge = $("myDeviceBadge");
  if (!bar || !chips) return;
  if (badge) badge.textContent = `${myDeviceLabel} (${myDeviceId.slice(-6)})`;
  const now = Date.now();
  for (const [id, info] of knownSameAccountDevices.entries()) {
    if (now - info.lastSeen > 120000) knownSameAccountDevices.delete(id);
  }
  const others = Array.from(knownSameAccountDevices.values()).filter(d => d.deviceId !== myDeviceId);
  if (others.length === 0) { bar.classList.add("hidden"); chips.innerHTML = ""; return; }
  bar.classList.remove("hidden");
  chips.innerHTML = "";
  others.forEach((d) => {
    const chip = document.createElement("span");
    chip.className = "chip device-chip";
    chip.textContent = `📱 ${d.label || d.deviceId}`;
    chip.title = `Same account on ${d.label || d.deviceId} — click to select`;
    chip.onclick = () => {
      selectedContactChipEmail = currentUser?.email || "";
      activePeerDeviceId = d.deviceId;
      $("peerEmailInput").value = currentUser?.email || "";
      renderHistoryChips();
      showToast(`Selected your ${d.label || "other"} device — click Connect`);
      ErrorLogger.logAction("DEVICE", "selected_same_account_device", { targetDeviceId: d.deviceId, label: d.label });
    };
    chips.appendChild(chip);
  });
}

async function saveVerboseLogToFile() {
  const report = ErrorLogger.formatVerboseReport({ ...getDiagnosticContext?.() || {}, deviceId: myDeviceId, deviceLabel: myDeviceLabel });
  const filename = `secure-comm-verbose-log-v${EXTENSION_VERSION}.txt`;
  try {
    if (typeof window.showSaveFilePicker === "function") {
      const handle = await window.showSaveFilePicker({ suggestedName: filename });
      const writable = await handle.createWritable();
      await writable.write(report);
      await writable.close();
      showToast(`Saved ${filename}`);
      return;
    }
  } catch (err) {
    if (err && err.name === "AbortError") { showToast("Save cancelled."); return; }
  }
  const blob = new Blob([report], { type: "text/plain;charset=utf-8" });
  const url = URL.createObjectURL(blob);
  const a = document.createElement("a");
  a.href = url; a.download = filename; a.click();
  setTimeout(() => URL.revokeObjectURL(url), 5000);
  showToast(`Saved ${filename}`);
}

async function submitReportByKind(kind) {
  const isVerbose = kind === "verbose";
  const report = isVerbose
    ? ErrorLogger.formatVerboseReport({ ...getDiagnosticContext?.() || {}, deviceId: myDeviceId, deviceLabel: myDeviceLabel })
    : (typeof ErrorLogger.formatReport === "function" ? ErrorLogger.formatReport({}) : "");
  const label = isVerbose ? "Verbose Action Log" : "Diagnostic Error Report";
  const title = encodeURIComponent(`[v${EXTENSION_VERSION}] ${label}`);
  try { await navigator.clipboard.writeText(report); } catch {}
  const issueUrl = `${GITHUB_ISSUES_NEW_URL}?title=${title}&body=${encodeURIComponent("Report copied to clipboard (paste below if needed):\n\n```text\n" + report.slice(0, 4500) + "\n```")}`;
  chrome.tabs.create({ url: issueUrl });
  showToast(`${label} ready — copied & opened report page.`);
}

if ($("verboseDebugChk")) {
  $("verboseDebugChk").addEventListener("change", (e) => {
    const on = Boolean(e.target.checked);
    ErrorLogger.setVerboseEnabled(on);
    showToast(on ? "Verbose plaintext logging ENABLED." : "Verbose plaintext logging DISABLED.");
    if (!on && ErrorLogger.getVerboseEntries().length > 0) {
      if (confirm("Verbose debug mode disabled. Save the plaintext action log to a file now?")) {
        saveVerboseLogToFile();
      }
    }
  });
}
if ($("saveVerboseBtn")) $("saveVerboseBtn").addEventListener("click", saveVerboseLogToFile);
if ($("sendVerboseBtn")) {
  $("sendVerboseBtn").addEventListener("click", () => {
    reportKindPending = "verbose";
    if ($("sendConsentModal")) $("sendConsentModal").classList.remove("hidden");
  });
}
if ($("sendErrorsBtn")) {
  $("sendErrorsBtn").addEventListener("click", () => { reportKindPending = "errors"; });
}
if ($("confirmSendConsentBtn")) {
  $("confirmSendConsentBtn").addEventListener("click", () => {
    submitReportByKind(reportKindPending || "errors");
  });
}



async function syncCipherAcrossGroupAndPeers(targetCipher, reason = "sync") {
  const cleanCipher = String(targetCipher || (CryptoLayer.getFileCipher ? CryptoLayer.getFileCipher() : "ML-KEM-1024+AES-GCM-256"));
  await CryptoLayer.setFileCipher(cleanCipher);
  syncCipherSelectUI(cleanCipher);

  const recipients = getConferenceRecipients();
  const meLower = (currentUser?.email || "").trim().toLowerCase();
  const allTargets = new Set(recipients);
  const grp = getSelectedGroup();
  if (grp && Array.isArray(grp.members)) {
    grp.members.forEach(m => {
      const em = String(m || "").trim().toLowerCase();
      if (em && em !== meLower) allTargets.add(em);
    });
  }

  // Send over all open DataChannels if encrypted session is ready
  if (CryptoLayer.isReady()) {
    try {
      await broadcastEncryptedControlToPeers({ kind: "file-cipher-switch", cipher: cleanCipher, reason });
    } catch {}
  }

  // Also send out-of-band signaling cipher-sync so peers that aren't on the same DC still align
  for (const em of allTargets) {
    sendSignal({
      type: "group-cipher-sync",
      to: em,
      from: currentUser?.email,
      cipher: cleanCipher,
      groupId: grp?.id || activeGroupId || null,
      callId: activeGroupCallId || null,
      reason
    });
  }
}

const pendingCipherQuorum = new Map();

function getAllActiveRemotePeers() {
  const meLower = String(currentUser?.email || "").trim().toLowerCase();
  const peers = new Set();
  if (typeof ConferenceMesh !== "undefined" && ConferenceMesh?.getRemotePeers) {
    ConferenceMesh.getRemotePeers().forEach(p => { if (p && p !== meLower) peers.add(String(p).toLowerCase()); });
  }
  getOpenPeerChannels().forEach(c => {
    const em = String(c?.email || "").trim().toLowerCase();
    if (em && em !== meLower) peers.add(em);
  });
  (activeGroupId ? (savedGroups.find(g => g.id === activeGroupId)?.members || []) : []).forEach(m => {
    const em = String(m || "").trim().toLowerCase();
    if (em && em !== meLower) peers.add(em);
  });
  if (activePeerEmail) {
    const p = String(activePeerEmail).trim().toLowerCase();
    if (p && p !== meLower) peers.add(p);
  }
  return Array.from(peers);
}

if ($("cipherSelect")) {
  $("cipherSelect").addEventListener("change", async (e) => {
    const prevCipher = normalizeSessionCipherValue(CryptoLayer.getFileCipher ? CryptoLayer.getFileCipher() : "ML-KEM-1024+AES-GCM-256");
    const chosen = normalizeSessionCipherValue(e.target.value);
    const remotes = getAllActiveRemotePeers();

    if (remotes.length === 0) {
      await CryptoLayer.setFileCipher(chosen);
      await Vault.setLocal("selectedCipher", chosen).catch(() => {});
      syncCipherSelectUI(chosen);
      addSystemMessage(`Cipher set locally to ${chosen} (no connected peers).`);
      return;
    }

    const proposalId = `cprop-${++cipherEpoch}-${Date.now().toString(36)}`;
    e.target.disabled = true;
    setPqcRekeying(true, "verifying all peers...");
    addSystemMessage(`Proposing cipher ${chosen} to ${remotes.length} peer(s) — awaiting handshake & verification from all...`);

    const quorumResult = await new Promise((resolve) => {
      const rec = {
        proposalId,
        cipher: chosen,
        required: new Set(remotes),
        acked: new Set(),
        rejected: new Set(),
        check: null
      };
      const done = (ok) => {
        clearTimeout(timer);
        pendingCipherQuorum.delete(proposalId);
        resolve(ok);
      };
      rec.check = () => {
        if (rec.rejected.size > 0) return done(false);
        const allOk = Array.from(rec.required).every(peer => rec.acked.has(peer));
        if (allOk) return done(true);
      };
      const timer = setTimeout(() => done(false), 6000);
      pendingCipherQuorum.set(proposalId, rec);

      for (const peer of remotes) {
        sendSignal({
          type: "cipher-change-propose",
          to: peer,
          from: currentUser?.email,
          proposalId,
          cipher: chosen,
          epoch: cipherEpoch,
          participants: [currentUser?.email, ...remotes]
        });
      }
    });

    e.target.disabled = false;
    if (!quorumResult) {
      e.target.value = prevCipher;
      await CryptoLayer.setFileCipher(prevCipher);
      syncCipherSelectUI(prevCipher);
      setPqcRekeying(false);
      for (const peer of remotes) {
        sendSignal({
          type: "cipher-change-abort",
          to: peer,
          from: currentUser?.email,
          proposalId,
          revertCipher: prevCipher
        });
      }
      addSystemMessage(`Cipher handshake timed out or was rejected — reverted all peers to ${prevCipher}.`);
      showToast(`Cipher change aborted — not all peers verified.`, 4000);
      return;
    }

    cipherHandshakeDone = true;
    await CryptoLayer.setFileCipher(chosen);
    await Vault.setLocal("selectedCipher", chosen).catch(() => {});
    syncCipherSelectUI(chosen);
    setPqcRekeying(false);
    const verifiedList = [String(currentUser?.email || "").toLowerCase(), ...remotes].filter(Boolean);
    for (const peer of remotes) {
      sendSignal({
        type: "cipher-change-commit",
        to: peer,
        from: currentUser?.email,
        proposalId,
        cipher: chosen,
        epoch: cipherEpoch,
        verifiedPeers: verifiedList
      });
    }
    broadcastEncryptedControlToPeers({ kind: "file-cipher-switch", cipher: chosen, epoch: cipherEpoch }).catch(() => {});
    addSystemMessage(`Cipher handshake verified across all ${verifiedList.length} peer(s): ${chosen}`);
    showToast(`All ${verifiedList.length} peers verified ${chosen}`, 3500);
    return;
    const targetCipher = e.target.value;
    if (activeOutgoingSending) {
      addSystemMessage("Cipher switch queued until current file transfer finishes...");
      while (activeOutgoingSending) { await new Promise(r => setTimeout(r, 250)); }
    }
    if (!isPqMeshVerified()) {
      e.target.value = "ML-KEM-1024+AES-GCM-256";
      syncCipherLockUI();
      showToast("Cipher change blocked until all peers establish & verify ML-KEM connection.", 4000);
      addSystemMessage("Cipher change blocked: waiting for solid ML-KEM verification across all users.");
      return;
    }
    await CryptoLayer.setFileCipher(targetCipher);
    syncCipherSelectUI(targetCipher);
    await Vault.setLocal("selectedCipher", targetCipher).catch(() => {});
    if (!dataChannel || dataChannel.readyState !== "open" || !CryptoLayer.isReady()) {
      addSystemMessage(`Cipher set to ${targetCipher} (${CryptoLayer.isQuantumSafeCipher(targetCipher) ? "quantum safe" : "not quantum safe"}).`);
      return;
    }
    setPqcRekeying(true, "rekeying");
    addSystemMessage(`Requesting encryption change to ${targetCipher}...`);
    try {
      const peerCount = await broadcastEncryptedControlToPeers({ kind: "file-cipher-switch", cipher: targetCipher });
      if (peerCount === 0) await sendEncryptedControl({ kind: "file-cipher-switch", cipher: targetCipher });
      await syncCipherAcrossGroupAndPeers(targetCipher, "manual-select");
      addSystemMessage(`Broadcast cipher switch (${targetCipher}) to ${Math.max(1, peerCount)} connected peer(s).`);
      await new Promise((resolve) => {
        const timer = setTimeout(() => {
          setPqcRekeying(false);
          syncCipherSelectUI(targetCipher);
          resolve();
        }, 4000);
        window.__scCipherAckResolver = (ackCipher) => {
          clearTimeout(timer);
          const finalCipher = ackCipher || targetCipher;
          setPqcRekeying(false);
          syncCipherSelectUI(finalCipher);
          addSystemMessage(`Encryption updated and verified with peer: ${finalCipher}`);
          resolve(finalCipher);
        };
      });
    } catch (err) {
      setPqcRekeying(false);
      syncCipherSelectUI(targetCipher);
      addSystemMessage(`Cipher switch failed: ${err.message}`);
    } finally {
      window.__scCipherAckResolver = null;
      syncCipherSelectUI(targetCipher);
    }
  });
}



// --- v2.7.105: ML-KEM PQ Mesh Verification Gate & Broadcast Cipher Switch ---
const pqRehandshakeAttempts = new Map(); // peerLower -> count
const verifiedPqPeers = new Set(); // peerLower confirmed ML-KEM verified

function getExpectedGroupPeers() {
  const meLower = (currentUser?.email || "").trim().toLowerCase();
  const grp = getSelectedGroup();
  const peers = new Set();
  if (grp && Array.isArray(grp.members)) {
    grp.members.forEach(m => {
      const em = String(m || "").trim().toLowerCase();
      if (em && em !== meLower) peers.add(em);
    });
  }
  for (const em of groupMeshState.connected) {
    if (em && em !== meLower) peers.add(em);
  }
  if (peers.size === 0 && activePeerEmail) {
    const p = String(activePeerEmail).trim().toLowerCase();
    if (p && p !== meLower) peers.add(p);
  }
  return Array.from(peers);
}

function isPqMeshVerified() {
  const peers = getExpectedGroupPeers();
  if (peers.length === 0) return false;
  return peers.every((em) => {
    const sess = peerSessions.get(em);
    const dcOpen = Boolean(sess && sess.dc && sess.dc.readyState === "open");
    const ready = Boolean(CryptoLayer.isReady(em) || CryptoLayer.isReady());
    const suite = CryptoLayer.getSuite(em) || CryptoLayer.getSuite() || "";
    const isPq = suite.includes("ML-KEM") || verifiedPqPeers.has(em);
    return dcOpen && ready && isPq;
  });
}

function syncCipherLockUI() {
  const sel = $("cipherSelect");
  if (!sel) return;
  const peers = getExpectedGroupPeers();
  const verified = peers.length > 0 && isPqMeshVerified();
  sel.disabled = !verified;
  sel.title = verified
    ? "All peers ML-KEM verified — select a cipher to signal all users"
    : "Locked to ML-KEM PQ cipher until all peers establish & verify connection";
}


function getPeerTransport(email) {
  const k = String(email || "").trim().toLowerCase();
  return k ? peerConnections.get(k) || null : null;
}

function setPeerTransport(email, entry) {
  const k = String(email || "").trim().toLowerCase();
  if (!k) return;
  const prev = peerConnections.get(k) || {};
  const merged = { ...prev, ...entry, peerEmail: k };
  peerConnections.set(k, merged);
  registerPeerSession(k, {
    pc: merged.pc || null,
    dc: merged.dc || null,
    cryptoReady: Boolean(CryptoLayer.isReady(k) || CryptoLayer.isReady()),
    suite: CryptoLayer.getSuite(k) || CryptoLayer.getSuite(),
    fingerprint: CryptoLayer.getFingerprint(k) || CryptoLayer.getFingerprint(),
    lastActivityTs: merged.lastActivityTs || Date.now()
  });
}

function closePeerTransport(email) {
  const k = String(email || "").trim().toLowerCase();
  if (!k) return;
  const rec = peerConnections.get(k);
  peerConnections.delete(k);
  peerSessions.delete(k);
  verifiedPqPeers.delete(k);
  if (rec?.dc) detachAndCloseDataChannel(rec.dc);
  if (rec?.pc) detachAndClosePc(rec.pc);
}

function registerPeerSession(email, sessionInfo) {
  if (!email) return;
  peerSessions.set(String(email).toLowerCase(), { email: String(email).toLowerCase(), ...sessionInfo });
}

function getOpenPeerChannels() {
  const out = [];
  const seen = new Set();
  for (const [email, rec] of peerConnections.entries()) {
    if (rec && rec.dc && rec.dc.readyState === "open") {
      out.push({ email, dc: rec.dc, pc: rec.pc || null });
      seen.add(email);
    }
  }
  for (const [email, info] of peerSessions.entries()) {
    if (!seen.has(email) && info && info.dc && info.dc.readyState === "open") {
      out.push({ email, dc: info.dc, pc: info.pc || null });
      seen.add(email);
    }
  }
  if (out.length === 0 && activePeerEmail && dataChannel && dataChannel.readyState === "open") {
    out.push({ email: String(activePeerEmail).toLowerCase(), dc: dataChannel, pc: pc || null });
  }
  return out;
}

async function broadcastEncryptedControlToPeers(obj) {
  if (!CryptoLayer.isReady()) return 0;
  const enc = await CryptoLayer.encryptText(JSON.stringify(obj));
  const channels = getOpenPeerChannels();
  let sent = 0;
  for (const { dc } of channels) {
    try {
      dc.send(enc);
      sent++;
    } catch {}
  }
  return sent;
}

function renderGroupsBar() {
  const bar = $("groupsBar");
  const chips = $("groupsChips");
  const badge = $("activeGroupBadge");
  if (!bar || !chips) return;
  if (!Array.isArray(savedGroups) || savedGroups.length === 0) {
    bar.classList.add("hidden");
    chips.innerHTML = "";
    if (badge) badge.classList.add("hidden");
    return;
  }
  bar.classList.remove("hidden");
  chips.innerHTML = "";
  const activeGrp = savedGroups.find(g => g.id === activeGroupId);
  if (badge) {
    badge.classList.remove("hidden");
    badge.textContent = activeGrp ? activeGrp.name : "No group";
  }
  savedGroups.forEach((g) => {
    const chip = document.createElement("span");
    chip.className = g.id === activeGroupId ? "chip group-chip active-group" : "chip group-chip";
    chip.textContent = `${g.name} (${(g.members || []).length})`;
    chip.title = `Members: ${(g.members || []).join(", ")}`;
    chip.onclick = () => {
      activeGroupId = activeGroupId === g.id ? null : g.id;
      renderGroupsBar();
      syncGroupFlashingRoster(false);
      showToast(activeGroupId ? `Active group: ${g.name}` : "Cleared active group");
    };
    chips.appendChild(chip);
  });
}

function openCreateGroupModal() {
  const list = $("groupMembersList");
  const nameInput = $("groupNameInput");
  const errEl = $("groupModalError");
  if (nameInput) nameInput.value = "";
  if (errEl) { errEl.classList.add("hidden"); errEl.textContent = ""; }
  if (list) {
    list.innerHTML = "";
    const emails = getAllKnownContactEmails();
    if (emails.length === 0) {
      list.innerHTML = '<div class="status-text" style="font-size:11px;">No contacts yet. Import or connect with contacts first.</div>';
    } else {
      emails.forEach((email) => {
        const row = document.createElement("label");
        row.className = "contact-pick-row";
        const chk = document.createElement("input");
        chk.type = "checkbox";
        chk.value = email;
        const info = document.createElement("div");
        info.className = "contact-pick-info";
        const nm = document.createElement("span");
        nm.className = "contact-pick-name";
        nm.textContent = getDisplayName(email);
        const em = document.createElement("span");
        em.className = "contact-pick-email";
        em.textContent = email;
        info.append(nm, em);
        row.append(chk, info);
        list.appendChild(row);
      });
    }
  }
  const modal = $("groupModal");
  if (modal) modal.classList.remove("hidden");
}

if ($("newGroupBtn")) $("newGroupBtn").addEventListener("click", () => { $("menuBar")?.classList.add("hidden"); openCreateGroupModal(); });
if ($("cancelGroupBtn")) $("cancelGroupBtn").addEventListener("click", () => $("groupModal").classList.add("hidden"));
if ($("saveGroupBtn")) {
  $("saveGroupBtn").addEventListener("click", async () => {
    const name = ($("groupNameInput")?.value || "").trim();
    const errEl = $("groupModalError");
    const checked = Array.from(document.querySelectorAll('#groupMembersList input[type="checkbox"]:checked')).map(el => el.value.toLowerCase());
    if (!name) {
      if (errEl) { errEl.textContent = "Enter a group name."; errEl.classList.remove("hidden"); }
      return;
    }
    if (checked.length < 1) {
      if (errEl) { errEl.textContent = "Select at least 1 contact."; errEl.classList.remove("hidden"); }
      return;
    }
    const grp = {
      id: crypto.randomUUID(),
      name,
      members: checked,
      createdAt: new Date().toISOString()
    };
    savedGroups.unshift(grp);
    activeGroupId = grp.id;
    await Vault.setLocal("savedGroups", savedGroups).catch(() => {});
    $("groupModal").classList.add("hidden");
    renderGroupsBar();
    showToast(`Group "${name}" created!`);
    addSystemMessage(`Created group "${name}" with ${checked.length} member(s): ${checked.join(", ")}.`);
  });
}


function renderRemoteMeshTile(peerEmail, stream) {
  const grid = $("remoteMeshGrid");
  if (!grid || !stream) return;
  grid.classList.remove("hidden");
  const key = String(peerEmail || "").toLowerCase();
  const safeId = key.replace(/[^a-z0-9]/g, "_");
  let tile = document.getElementById(`mesh-tile-${safeId}`);
  if (!tile) {
    tile = document.createElement("div");
    tile.className = "mesh-peer-tile";
    tile.id = `mesh-tile-${safeId}`;
    const lbl = document.createElement("div");
    lbl.className = "mesh-peer-label";
    lbl.textContent = getDisplayName(peerEmail);
    const vid = document.createElement("video");
    vid.autoplay = true;
    vid.playsInline = true;
    vid.muted = true;
    const aud = document.createElement("audio");
    aud.autoplay = true;
    aud.playsInline = true;
    tile.append(lbl, vid, aud);
    grid.appendChild(tile);
  }
  const vid = tile.querySelector("video");
  const aud = tile.querySelector("audio");
  if (vid && stream.getVideoTracks().length > 0) {
    vid.srcObject = stream;
    vid.classList.remove("hidden");
    vid.play().catch(() => {});
  }
  if (aud && stream.getAudioTracks().length > 0) {
    aud.srcObject = stream;
    aud.play().catch(() => {});
  }
}


// --- v2.7.94: Group Mesh Lifecycle, Reconnect, Delivery & Termination ACKs ---
const groupMeshState = {
  groupId: null,
  members: new Set(),          // emailLower (excluding self)
  connected: new Set(),        // emailLower confirmed connected
  failed: new Set(),           // emailLower failed/timed-out
  pendingConnect: new Map(),   // emailLower -> { timer, resolve }
  pendingTermAck: new Map(),   // emailLower -> { acked: boolean, timer }
  reconnectTimers: new Map(),  // emailLower -> timerId
  reconnectAttempts: new Map() // emailLower -> count
};

function clearGroupMeshTimers() {
  for (const [, v] of groupMeshState.pendingConnect.entries()) {
    if (v?.timer) clearTimeout(v.timer);
  }
  groupMeshState.pendingConnect.clear();
  for (const [, v] of groupMeshState.pendingTermAck.entries()) {
    if (v?.timer) clearTimeout(v.timer);
  }
  groupMeshState.pendingTermAck.clear();
  for (const [, tid] of groupMeshState.reconnectTimers.entries()) {
    clearTimeout(tid);
  }
  groupMeshState.reconnectTimers.clear();
  groupMeshState.reconnectAttempts.clear();
}

function syncGroupFlashingRoster(allDoneBanner = false) {
  const rosterEl = $("groupConnectedPeers");
  if (!rosterEl) return;
  rosterEl.innerHTML = "";

  const meLower = (currentUser?.email || "").trim().toLowerCase();
  const grp = getSelectedGroup();
  const displaySet = new Set(Array.from(groupMeshState.connected));
  if (grp && Array.isArray(grp.members)) {
    grp.members.forEach(m => {
      const em = String(m || "").trim().toLowerCase();
      if (em && em !== meLower && (groupMeshState.connected.has(em) || peerSessions.has(em))) {
        displaySet.add(em);
      }
    });
  }
  if (meLower && displaySet.size > 0) displaySet.add(meLower);

  const pills = Array.from(displaySet).map((em) => {
    const pill = document.createElement("span");
    pill.className = "peer-flash-pill";
    const isOrig = activeGroupOriginator && em === activeGroupOriginator.toLowerCase();
    pill.textContent = `● ${getDisplayName(em)}${isOrig ? " (Host)" : ""}`;
    return pill;
  });

  if (allDoneBanner && groupMeshState.members.size > 0 && groupMeshState.connected.size >= groupMeshState.members.size) {
    const badge = document.createElement("span");
    badge.className = "peer-flash-pill";
    badge.textContent = `✓ All ${groupMeshState.members.size} connected`;
    rosterEl.appendChild(badge);
  }
  pills.forEach(p => rosterEl.appendChild(p));
}

function promptAddFailedGroupMember(email) {
  const clean = String(email || "").trim().toLowerCase();
  if (!clean) return;
  const grp = getSelectedGroup();
  const gName = grp ? grp.name : "the group";
  if (confirm(`Failed to connect to ${getDisplayName(clean)} (${clean}). Add them to "${gName}" / retry?`)) {
    if (grp && Array.isArray(grp.members) && !grp.members.includes(clean)) {
      grp.members.push(clean);
      Vault.setLocal("savedGroups", savedGroups).catch(() => {});
      renderGroupsBar();
    }
    groupMeshState.failed.delete(clean);
    groupMeshState.members.add(clean);
    sendGroupConnectRequestToMember(clean);
  }
}

function scheduleGroupMemberReconnect(email) {
  const clean = String(email || "").trim().toLowerCase();
  if (!clean || !groupMeshState.members.has(clean)) return;
  if (groupMeshState.reconnectTimers.has(clean)) return;

  const attempts = (groupMeshState.reconnectAttempts.get(clean) || 0) + 1;
  groupMeshState.reconnectAttempts.set(clean, attempts);
  const delay = Math.min(2000 * attempts, 15000);

  addSystemMessage(`Connection to ${getDisplayName(clean)} dropped — reconnecting in ${Math.round(delay / 1000)}s (attempt ${attempts})...`);
  const tid = setTimeout(() => {
    groupMeshState.reconnectTimers.delete(clean);
    if (!groupMeshState.members.has(clean) || groupMeshState.connected.has(clean)) return;
    sendGroupConnectRequestToMember(clean);
  }, delay);
  groupMeshState.reconnectTimers.set(clean, tid);
}

function sendGroupConnectRequestToMember(email) {
  const clean = String(email || "").trim().toLowerCase();
  if (!clean || !currentUser?.email) return;
  const existing = groupMeshState.pendingConnect.get(clean);
  if (existing?.timer) clearTimeout(existing.timer);

  const timer = setTimeout(() => {
    groupMeshState.pendingConnect.delete(clean);
    if (!groupMeshState.connected.has(clean)) {
      groupMeshState.failed.add(clean);
      addSystemMessage(`Connect timed out for ${getDisplayName(clean)}.`);
      promptAddFailedGroupMember(clean);
    }
  }, 12000);

  groupMeshState.pendingConnect.set(clean, { timer });
  sendSignal({
    type: "connect-request",
    to: clean,
    from: currentUser.email,
    fromDeviceId: myDeviceId,
    fromDeviceLabel: myDeviceLabel,
    groupId: groupMeshState.groupId || activeGroupId || null,
    callId: activeGroupCallId || null,
    originator: currentUser.email.toLowerCase()
  });
}

function markGroupMemberConnected(email) {
  const clean = String(email || "").trim().toLowerCase();
  if (!clean) return;
  const pending = groupMeshState.pendingConnect.get(clean);
  if (pending?.timer) clearTimeout(pending.timer);
  if (typeof pending?.resolve === "function") pending.resolve(true);
  groupMeshState.pendingConnect.delete(clean);
  const rtid = groupMeshState.reconnectTimers.get(clean);
  if (rtid) clearTimeout(rtid);
  groupMeshState.reconnectTimers.delete(clean);
  groupMeshState.reconnectAttempts.delete(clean);

  groupMeshState.failed.delete(clean);
  groupMeshState.connected.add(clean);
  activeGroupCallParticipants.add(clean);
  if (currentUser?.email) activeGroupCallParticipants.add(currentUser.email.toLowerCase());

  const allConnected = groupMeshState.members.size > 0 &&
    Array.from(groupMeshState.members).every(m => groupMeshState.connected.has(m));
  syncGroupFlashingRoster(allConnected);
  renderGroupRosterAndHighlight();
  addInlineJoinNotice(clean);
  if (allConnected) {
    addSystemMessage(`All ${groupMeshState.members.size} group member(s) connected and flashing.`);
    showToast(`All ${groupMeshState.members.size} group members connected!`);
  }
}

// --- v2.7.102: Sequential Group Calling & Hello Everyone Invisible ACK ---
async function connectSinglePeerAndWait(peerEmail, timeoutMs = 12000) {
  const clean = String(peerEmail || "").trim().toLowerCase();
  if (!clean) return false;
  return new Promise((resolve) => {
    const existing = groupMeshState.pendingConnect.get(clean);
    if (existing?.timer) clearTimeout(existing.timer);
    const timer = setTimeout(() => {
      groupMeshState.pendingConnect.delete(clean);
      groupMeshState.failed.add(clean);
      resolve(false);
    }, timeoutMs);
    groupMeshState.pendingConnect.set(clean, { timer, resolve });
    sendSignal({
      type: "connect-request",
      to: clean,
      from: currentUser.email,
      fromDeviceId: myDeviceId,
      fromDeviceLabel: myDeviceLabel,
      groupId: groupMeshState.groupId || activeGroupId || null,
      callId: activeGroupCallId || null,
      originator: currentUser.email.toLowerCase()
    });
  });
}

async function sendHelloEveryoneTest(targets, groupId) {
  const msgId = crypto.randomUUID();
  const text = "Hello Everyone";
  const payloadObj = { kind: "chat", id: msgId, sender: currentUser.email, text, groupId, isGroupTest: true };
  addChatMessage({ id: msgId, sender: currentUser.email, text, isMe: true, status: "sent" });
  recordTranscriptMessage({ id: msgId, sender: currentUser.email, isMe: true, text, ts: formatDateTime(new Date()), status: "sent" });
  groupMeshState.helloAcks = { msgId, total: targets.length, pending: new Set(targets), received: new Set() };
  for (const em of targets) {
    const sess = peerSessions.get(em);
    if (sess?.dc?.readyState === "open" && CryptoLayer.isReady()) {
      try {
        const enc = await CryptoLayer.encryptText(JSON.stringify(payloadObj), em);
        sess.dc.send(enc);
      } catch {}
    }
    sendSignal({ type: "group-hello-probe", to: em, from: currentUser.email, msgId, groupId });
  }
  addSystemMessage(`Sent "Hello Everyone" to ${targets.length} connected member(s) — awaiting invisible ACKs...`);
}

async function connectSelectedGroupWithTracking() {
  const grp = getSelectedGroup();
  if (!grp || !Array.isArray(grp.members) || grp.members.length === 0) {
    return showToast("Select a group first.");
  }
  const meLower = (currentUser?.email || "").trim().toLowerCase();
  const queue = Array.from(new Set(
    grp.members.map(m => String(m || "").trim().toLowerCase()).filter(m => m && m !== meLower)
  ));
  if (queue.length === 0) return showToast("No other members in this group.");

  clearGroupMeshTimers();
  groupMeshState.groupId = grp.id;
  groupMeshState.members = new Set(queue);
  groupMeshState.connected.clear();
  groupMeshState.failed.clear();
  callTerminatedState = false;
  activeGroupCallId = `grp-${grp.id}-${Date.now().toString(36)}`;
  activeGroupOriginator = meLower;
  activeGroupRosterGroupId = grp.id;
  activeGroupCallParticipants = new Set([meLower]);

  // Define highest cipher for all connections upfront (changeable later via #cipherSelect)
  const highestCipher = "ML-KEM-1024+AES-GCM-256";
  await CryptoLayer.setFileCipher(highestCipher);
  syncCipherSelectUI(highestCipher);

  addSystemMessage(`Group "${grp.name}": connecting sequentially to ${queue.length} member(s) using ${highestCipher}...`);
  const connectedNow = [];
  for (let i = 0; i < queue.length; i++) {
    const peer = queue[i];
    addSystemMessage(`[${i + 1}/${queue.length}] Connecting to ${getDisplayName(peer)}...`);
    sendSignal({ type: "group-invite", to: peer, from: currentUser.email, group: grp, cipher: highestCipher });
    sendSignal({ type: "group-cipher-sync", to: peer, from: currentUser.email, cipher: highestCipher, groupId: grp.id, callId: activeGroupCallId });
    const ok = await connectSinglePeerAndWait(peer, 12000);
    if (ok) {
      connectedNow.push(peer);
      markGroupMemberConnected(peer);
      addSystemMessage(`[${i + 1}/${queue.length}] Connected & flashing: ${getDisplayName(peer)}`);
    } else {
      addSystemMessage(`[${i + 1}/${queue.length}] Skipped ${getDisplayName(peer)} (offline/timed out).`);
    }
  }
  const verifiedPeers = [];
  for (const em of connectedNow) {
    const sess = peerSessions.get(em);
    const dcOk = Boolean(sess && sess.dc && sess.dc.readyState === "open");
    const cryptoOk = Boolean(CryptoLayer.isReady(em) || CryptoLayer.isReady());
    if (dcOk && cryptoOk) {
      verifiedPeers.push(em);
    } else {
      addSystemMessage(`Skipping Hello ACK probe for ${getDisplayName(em)} (channel/crypto not ready yet).`);
    }
  }
  if (verifiedPeers.length > 0) {
    await sendHelloEveryoneTest(verifiedPeers, grp.id);
  }
}

async function sendGroupMessageWithAck() {
  const text = ($("msgInput")?.value || "").trim();
  if (!text) return;
  const grp = getSelectedGroup();
  const recipients = getConferenceRecipients();
  if (!grp || recipients.length === 0) {
    return sendMessage();
  }
  const id = crypto.randomUUID();
  const ts = formatDateTime(new Date());
  const payloadObj = { kind: "chat", id, sender: currentUser.email, text, groupId: grp.id, groupName: grp.name };
  let dcSent = 0;
  let relaySent = 0;

  for (const em of recipients) {
    const rec = getPeerTransport(em);
    const sess = peerSessions.get(em);
    const dc = (rec?.dc && rec.dc.readyState === "open") ? rec.dc : ((sess?.dc && sess.dc.readyState === "open") ? sess.dc : null);
    if (dc && CryptoLayer.isReady(em)) {
      try {
        const peerEnc = await CryptoLayer.encryptText(JSON.stringify(payloadObj), em);
        dc.send(peerEnc);
        dcSent++;
        continue;
      } catch (err) {
        ErrorLogger.warn("CRYPTO", `Per-peer group encrypt failed for ${em}`, err);
      }
    }
    if (sendSignal({ type: "group-chat-relay", to: em, from: currentUser.email, groupId: grp.id, payload: payloadObj })) {
      relaySent++;
    }
  }

  if (dcSent === 0 && relaySent === 0) {
    ErrorLogger.warn("CHAT", "Group send failed: no ready DC and signaling offline", { recipients });
    return addSystemMessage("Encrypted session not established yet. Connect to a peer first.");
  }

  addChatMessage({ id, sender: currentUser.email, text, isMe: true, status: "sent" });
  recordTranscriptMessage({ id, sender: currentUser.email, isMe: true, text, ts, status: "sent" });
  $("msgInput").value = "";
  $("msgInput").focus();
  addSystemMessage(`Sent group message (${dcSent} P2P, ${relaySent} relay) across ${recipients.length} member(s).`);
}

async function terminateGroupConnectionWithAck() {
  const recipients = getConferenceRecipients();
  if (recipients.length === 0) {
    await terminateAllConnections(true, false);
    return;
  }
  groupMeshState.pendingTermAck.clear();
  for (const em of recipients) {
    groupMeshState.pendingTermAck.set(em, { acked: false, timer: null });
    sendSignal({ type: "group-terminate-request", to: em, from: currentUser?.email, groupId: groupMeshState.groupId || activeGroupId || null });
  }
  await new Promise((resolve) => {
    const checkDone = () => {
      const allAcked = Array.from(groupMeshState.pendingTermAck.values()).every(v => v.acked);
      if (allAcked) {
        clearTimeout(safety);
        resolve();
      }
    };
    const interval = setInterval(checkDone, 150);
    const safety = setTimeout(() => {
      clearInterval(interval);
      resolve();
    }, 3000);
    window.__scTermCheckFn = () => {
      clearInterval(interval);
      clearTimeout(safety);
      resolve();
    };
  });
  const ackedCount = Array.from(groupMeshState.pendingTermAck.values()).filter(v => v.acked).length;
  const missing = Array.from(groupMeshState.pendingTermAck.entries()).filter(([, v]) => !v.acked).map(([k]) => k);
  addSystemMessage(`Termination verified for ${ackedCount}/${recipients.length} user(s)` + (missing.length ? ` (no ACK yet: ${missing.join(", ")})` : " ✓"));
  clearGroupMeshTimers();
  groupMeshState.members.clear();
  groupMeshState.connected.clear();
  groupMeshState.failed.clear();
  await terminateAllConnections(false, true);
}

async function connectActiveGroupMesh() {
  const grp = savedGroups.find(g => g.id === activeGroupId);
  if (!grp || !Array.isArray(grp.members) || grp.members.length === 0) {
    return showToast("Select a group first.");
  }
  // Step 1: Ping all members and verify who is online & connected to the server
  const { online, offline } = await pingGroupMembers(grp);
  if (online.length === 0) {
    addSystemMessage(`Group Connect "${grp.name}": no members are online right now.`);
    showToast("No group members are online to connect.", 4000);
    return;
  }
  const meLower = currentUser.email.toLowerCase();
  callTerminatedState = false;
  activeGroupCallId = `grp-${grp.id}-${Date.now().toString(36)}`;
  activeGroupOriginator = meLower;
  activeGroupRosterGroupId = grp.id;
  activeGroupCallParticipants = new Set([meLower]);
  renderGroupRosterAndHighlight();

  // Step 2: Send all connected members a request to join the multi-party call/connect
  addSystemMessage(`Group Connect "${grp.name}": sending join requests to ${online.length} online member(s)...`);
  for (const member of online) {
    const mLower = member.toLowerCase();
    sendSignal({ type: "group-invite", to: mLower, from: currentUser.email, group: grp });
    sendSignal({
      type: "group-call-roster",
      to: mLower,
      from: currentUser.email,
      groupId: grp.id,
      callId: activeGroupCallId,
      originator: activeGroupOriginator,
      participants: Array.from(activeGroupCallParticipants)
    });
    sendSignal({
      type: "connect-request",
      to: mLower,
      from: currentUser.email,
      fromDeviceId: myDeviceId,
      fromDeviceLabel: myDeviceLabel,
      groupId: grp.id,
      callId: activeGroupCallId,
      originator: activeGroupOriginator
    });
  }
  if (offline.length > 0) {
    addSystemMessage(`Group Connect "${grp.name}": offline members skipped: ${offline.map(getDisplayName).join(", ")}.`);
  }
}

async function pingGroupMembers(grp) {
  if (!grp || !Array.isArray(grp.members) || grp.members.length === 0) {
    return { online: [], offline: [] };
  }
  const targets = Array.from(new Set(
    grp.members
      .map(m => String(m || "").trim().toLowerCase())
      .filter(m => m && (!currentUser || m !== currentUser.email.toLowerCase()))
  ));
  addSystemMessage(`Pinging group "${grp.name}" (${targets.length} member(s))...`);

  // Ask signaling server for any known online peers / roster first
  sendSignal({ type: "query-presence", emails: targets, from: currentUser?.email });
  sendSignal({ type: "who-is-online", emails: targets, from: currentUser?.email });

  // Send all presence-ping probes immediately so slow members have the full window
  const probePromises = targets.map((email) => checkPeerPresence(email));
  const rawResults = await Promise.all(probePromises);

  // Brief grace wait for any late pongs that arrived right at the timeout edge
  await new Promise(r => setTimeout(r, 350));

  const results = targets.map((email, i) => {
    const pres = rawResults[i] || { online: false, dnd: false };
    const cached = onlineContacts.get(email);
    const recentCached = Boolean(cached && cached.online && (Date.now() - cached.ts) < 20000);
    const isOnline = Boolean(pres.online || recentCached);
    if (isOnline) {
      onlineContacts.set(email, { online: true, dnd: Boolean(pres.dnd || cached?.dnd), ts: Date.now() });
    }
    return { email, online: isOnline, dnd: Boolean(pres.dnd || cached?.dnd) };
  });

  renderHistoryChips();
  renderGroupRosterAndHighlight();
  const online = results.filter(r => r.online).map(r => r.email);
  const offline = results.filter(r => !r.online).map(r => r.email);
  const onlineLabels = online.length > 0 ? online.map(getDisplayName).join(", ") : "none";
  const offlineLabels = offline.length > 0 ? offline.map(getDisplayName).join(", ") : "none";
  addSystemMessage(`Group "${grp.name}" ping results — Online: ${onlineLabels} | Offline: ${offlineLabels}`);
  showToast(`Online (${online.length}): ${onlineLabels}`, 4500);
  return { online, offline };
}

async function startActiveGroupAudioCall() {
  addSystemMessage("Multi-party audio/video calls are temporarily disabled in v2.7.134 (text mesh only).");
  showToast("Multi-party A/V disabled for now — use Group Connect for text chat.", 4000);
  return;
  const grp = savedGroups.find(g => g.id === activeGroupId);
  if (!grp || !Array.isArray(grp.members) || grp.members.length === 0) {
    return showToast("Select a group first.");
  }
  // Step 1: Ping all members and verify who is online & connected to the server
  const { online, offline } = await pingGroupMembers(grp);
  if (online.length === 0) {
    addSystemMessage(`Group Call "${grp.name}": no members are online right now.`);
    showToast("No group members are online to start a group call.", 4000);
    return;
  }
  const meLower = currentUser.email.toLowerCase();
  activeGroupCallId = `grp-${grp.id}-${Date.now().toString(36)}`;
  activeGroupOriginator = meLower;
  activeGroupRosterGroupId = grp.id;
  activeGroupCallParticipants = new Set([meLower]);
  inCall = true;
  syncCallButtonsUI();
  renderGroupRosterAndHighlight();

  // Step 2: Send all connected members a request to join the multi-party call
  addSystemMessage(`Group Call "${grp.name}": sending join requests to ${online.length} online member(s)...`);
  const sentAt = new Date().toISOString();
  for (const member of online) {
    const mLower = member.toLowerCase();
    sendSignal({
      type: "group-call-roster",
      to: mLower,
      from: currentUser.email,
      groupId: grp.id,
      callId: activeGroupCallId,
      originator: activeGroupOriginator,
      participants: Array.from(activeGroupCallParticipants)
    });
    sendSignal({
      type: "call-request",
      to: mLower,
      from: currentUser.email,
      groupId: grp.id,
      groupName: grp.name,
      callId: activeGroupCallId,
      originator: activeGroupOriginator,
      hasActiveP2p: false,
      sentAt
    });
  }
  if (offline.length > 0) {
    addSystemMessage(`Group Call "${grp.name}": skipped ${offline.length} offline member(s): ${offline.map(getDisplayName).join(", ")}.`);
  }
}

// Show Connect Group & Group Call buttons when a group is active
const baseRenderGroupsBar = renderGroupsBar;
renderGroupsBar = async function () {
  baseRenderGroupsBar();
  renderGroupRosterAndHighlight();
  if (getSelectedGroup()) syncTargetDisplayForGroup();
};
if ($("connectGroupBtn")) $("connectGroupBtn").addEventListener("click", connectSelectedGroupWithTracking);
if ($("callGroupBtn")) $("callGroupBtn").addEventListener("click", startActiveGroupAudioCall);




let ringSoundEnabled = true;
let ringBeepInterval = null;
let ringAudioCtx = null;

function playRingBeepOnce() {
  if (!ringSoundEnabled) return;
  try {
    const AudioCtx = window.AudioContext || window.webkitAudioContext;
    if (!AudioCtx) return;
    if (!ringAudioCtx) ringAudioCtx = new AudioCtx();
    const now = ringAudioCtx.currentTime;
    const osc = ringAudioCtx.createOscillator();
    const gain = ringAudioCtx.createGain();
    osc.type = "sine";
    osc.frequency.setValueAtTime(440, now);
    gain.gain.setValueAtTime(0.08, now);
    gain.gain.exponentialRampToValueAtTime(0.001, now + 0.35);
    osc.connect(gain);
    gain.connect(ringAudioCtx.destination);
    osc.start(now);
    osc.stop(now + 0.36);
  } catch {}
}

function startRingBeepLoop() {
  stopRingBeepLoop();
  playRingBeepOnce();
  ringBeepInterval = setInterval(playRingBeepOnce, 2000);
}

function stopRingBeepLoop() {
  if (ringBeepInterval) {
    clearInterval(ringBeepInterval);
    ringBeepInterval = null;
  }
}

function updateRingSoundBtnUI() {
  const btn = $("ringSoundBtn");
  if (!btn) return;
  btn.innerHTML = ringSoundEnabled ? "&#128266;" : "&#128263;";
  btn.title = ringSoundEnabled ? "Audio: ON (click to mute)" : "Audio muted (click to enable)";
}

if ($("ringSoundBtn")) {
  $("ringSoundBtn").addEventListener("click", async () => {
    ringSoundEnabled = !ringSoundEnabled;
    if (!ringSoundEnabled) stopRingBeepLoop();
  await Vault.setLocal("ringSoundEnabled", ringSoundEnabled).catch(() => {});
    updateRingSoundBtnUI();
    showToast(ringSoundEnabled ? "Audio: ON" : "Audio muted");
  });
}


// --- v2.7.66: Attachment Snippet Menu, Relay Video, and 3-Strike Passcode Protection ---
let relayVideoRecorder = null;
let relayVideoChunks = [];
let relayVideoB64 = null;
let relayVideoMime = "video/webm";
const passcodeAttempts = new Map(); // id -> count
const revokedPasscodeIds = new Set();

async function sha256Text(str) {
  const buf = new TextEncoder().encode(String(str));
  const dig = await crypto.subtle.digest("SHA-256", buf);
  return Array.from(new Uint8Array(dig)).map(b => b.toString(16).padStart(2, "0")).join("");
}

if ($("attachFileBtn") && $("attachMenuPopover")) {
  $("attachFileBtn").addEventListener("click", (e) => {
    e.stopPropagation();
    if (!isPeerConnected(activePeerEmail)) {
      return showToast("Connect to a peer first to send encrypted attachments.");
    }
    $("attachMenuPopover").classList.toggle("hidden");
  });
  document.addEventListener("click", () => $("attachMenuPopover")?.classList.add("hidden"));
}

if ($("attachFilesOptBtn")) {
  $("attachFilesOptBtn").addEventListener("click", () => {
    $("attachMenuPopover").classList.add("hidden");
    $("fileInput").value = "";
    $("fileInput").click();
  });
}

let activeSnippetKind = "audio";
let activeSnippetRecorder = null;
let activeSnippetChunks = [];
let activeSnippetBlob = null;
let activeSnippetMime = "audio/webm";
let activeSnippetTimerId = null;
let activeSnippetStartTs = 0;

function renderSealedEnvelopeCard({ id, sender, passHash, payload }) {
  const wrap = document.createElement("div");
  wrap.className = "msg-wrap peer";
  const card = document.createElement("div");
  card.className = "relay-card";

  const hdr = document.createElement("div");
  hdr.className = "relay-card-header";
  hdr.textContent = `✉️ SEALED ENVELOPE • ${getDisplayName(sender)}`;
  card.appendChild(hdr);

  const info = document.createElement("div");
  info.className = "relay-meta";
  info.textContent = "Passcode required to open envelope (3 attempts max, then revoked).";
  card.appendChild(info);

  const btn = document.createElement("button");
  btn.className = "success icon-btn";
  btn.textContent = "Enter Passcode to Open";
  btn.onclick = async () => {
    if (revokedPasscodeIds.has(id)) {
      info.textContent = "Envelope revoked after 3 failed passcode attempts.";
      btn.disabled = true;
      return;
    }
    const tries = passcodeAttempts.get(id) || 0;
    const guess = prompt(`Enter one-time passcode (${3 - tries} attempt(s) left):`);
    if (guess === null) return;
    const h = await sha256Text(guess);
    if (h !== passHash) {
      const nextTries = tries + 1;
      passcodeAttempts.set(id, nextTries);
      if (nextTries >= 3) {
        revokedPasscodeIds.add(id);
        info.textContent = "Envelope revoked after 3 failed passcode attempts.";
        btn.disabled = true;
        showToast("Passcode failed 3 times — envelope revoked.");
        const senderAddr = payload?.from || sender;
        if (senderAddr && currentUser?.email) {
          const noticeId = generateRelayId();
          const noticeItem = {
            relayId: noticeId,
            to: senderAddr,
            from: currentUser.email,
            fromName: currentUser.name || currentUser.email,
            kind: "text",
            text: `Notice: Relay [${id}] protected with a passcode was revoked after 3 incorrect passcode attempts.`,
            createdAt: new Date().toISOString(),
            offerInFlight: false
          };
          pendingRelayMessages.push(noticeItem);
          await persistPendingRelays();
          renderRelayCard({ ...noticeItem, isMe: true, statusText: `Revocation notice queued for ${getDisplayName(senderAddr)}...` });
          offerPendingRelayForRecipient(senderAddr).catch(() => {});
        }
      } else {
        info.textContent = `Incorrect passcode (${3 - nextTries} attempt(s) left).`;
        showToast(`Incorrect passcode (${3 - nextTries} attempt(s) left).`);
      }
      return;
    }
    passcodeAttempts.delete(id);
    card.innerHTML = "";
    card.appendChild(hdr);
    if (payload.kind === "relay") {
      if (payload.text) {
        const body = document.createElement("div");
        body.className = "relay-body-text";
        body.textContent = payload.text;
        card.appendChild(body);
      }
      if (payload.audioB64) {
        const aud = document.createElement("audio");
        aud.className = "relay-audio-player";
        aud.controls = true;
        aud.src = `data:${payload.audioMime || "audio/webm"};base64,${payload.audioB64}`;
        card.appendChild(aud);
      }
      if (payload.attachment && payload.attachment.dataB64) {
        const saveBtn = document.createElement("button");
        saveBtn.className = "success icon-btn";
        saveBtn.textContent = `Save As: ${payload.attachment.name}`;
        saveBtn.onclick = async () => {
          const bytes = fromB64(payload.attachment.dataB64);
          const blob = new Blob([bytes], { type: payload.attachment.type || "application/octet-stream" });
          if (chrome.downloads && typeof chrome.downloads.download === "function") {
            await saveBlobWithChromeDownloads(blob, sanitizeFileName(payload.attachment.name)).catch(() => {});
          }
        };
        card.appendChild(saveBtn);
      }
    } else {
      const body = document.createElement("div");
      body.className = "relay-body-text";
      body.textContent = payload.text || "";
      card.appendChild(body);
    }
  };
  card.appendChild(btn);
  wrap.appendChild(card);
  $("chatLog").appendChild(wrap);
  $("chatLog").scrollTop = $("chatLog").scrollHeight;
}

function openSnippetRecorderModal(kind) {
  if (!dataChannel || dataChannel.readyState !== "open" || !CryptoLayer.isReady()) {
    return showToast("Connect to a peer first.");
  }
  activeSnippetKind = kind;
  activeSnippetBlob = null;
  if ($("snippetModalTitle")) $("snippetModalTitle").textContent = kind === "video" ? "Record Video Snippet" : "Record Audio Snippet";
  if ($("snippetTimer")) $("snippetTimer").textContent = "00:00";
  if ($("snippetRecStartBtn")) $("snippetRecStartBtn").classList.remove("hidden");
  if ($("snippetRecStopBtn")) $("snippetRecStopBtn").classList.add("hidden");
  if ($("snippetVideoPreview")) { $("snippetVideoPreview").classList.add("hidden"); $("snippetVideoPreview").src = ""; }
  if ($("snippetAudioPreview")) { $("snippetAudioPreview").classList.add("hidden"); $("snippetAudioPreview").src = ""; }
  if ($("snippetSendBtn")) $("snippetSendBtn").disabled = true;
  $("snippetRecorderModal")?.classList.remove("hidden");
}

function stopSnippetRecorder() {
  if (activeSnippetTimerId) { clearInterval(activeSnippetTimerId); activeSnippetTimerId = null; }
  if (activeSnippetRecorder && activeSnippetRecorder.state !== "inactive") {
    try { activeSnippetRecorder.stop(); } catch {}
  }
  if ($("snippetRecStartBtn")) $("snippetRecStartBtn").classList.remove("hidden");
  if ($("snippetRecStopBtn")) $("snippetRecStopBtn").classList.add("hidden");
}

if ($("snippetRecStartBtn")) {
  $("snippetRecStartBtn").addEventListener("click", async () => {
    try {
      const isVideo = activeSnippetKind === "video";
      const stream = await navigator.mediaDevices.getUserMedia({ audio: true, video: isVideo });
      activeSnippetMime = isVideo
        ? (MediaRecorder.isTypeSupported("video/webm;codecs=vp8,opus") ? "video/webm;codecs=vp8,opus" : "video/webm")
        : (MediaRecorder.isTypeSupported("audio/webm;codecs=opus") ? "audio/webm;codecs=opus" : "audio/webm");
      activeSnippetChunks = [];
      activeSnippetBlob = null;
      const rec = new MediaRecorder(stream, { mimeType: activeSnippetMime });
      activeSnippetRecorder = rec;
      rec.ondataavailable = (ev) => { if (ev.data && ev.data.size > 0) activeSnippetChunks.push(ev.data); };
      rec.onstop = () => {
        stream.getTracks().forEach(t => t.stop());
        const blob = new Blob(activeSnippetChunks, { type: activeSnippetMime });
        activeSnippetBlob = blob;
        const url = URL.createObjectURL(blob);
        if (isVideo && $("snippetVideoPreview")) {
          $("snippetVideoPreview").src = url;
          $("snippetVideoPreview").classList.remove("hidden");
        } else if ($("snippetAudioPreview")) {
          $("snippetAudioPreview").src = url;
          $("snippetAudioPreview").classList.remove("hidden");
        }
        if ($("snippetSendBtn")) $("snippetSendBtn").disabled = false;
      };
      activeSnippetStartTs = Date.now();
      if ($("snippetTimer")) $("snippetTimer").textContent = "00:00";
      $("snippetRecStartBtn").classList.add("hidden");
      $("snippetRecStopBtn")?.classList.remove("hidden");
      rec.start();
      activeSnippetTimerId = setInterval(() => {
        const sec = Math.floor((Date.now() - activeSnippetStartTs) / 1000);
        if ($("snippetTimer")) $("snippetTimer").textContent = formatDuration(sec);
      }, 250);
    } catch (err) {
      showToast("Recording failed: " + err.message);
    }
  });
}

if ($("snippetRecStopBtn")) $("snippetRecStopBtn").addEventListener("click", stopSnippetRecorder);
if ($("snippetCancelBtn")) {
  $("snippetCancelBtn").addEventListener("click", () => {
    stopSnippetRecorder();
    $("snippetRecorderModal")?.classList.add("hidden");
  });
}
if ($("snippetSendBtn")) {
  $("snippetSendBtn").addEventListener("click", async () => {
    if (!activeSnippetBlob || !dataChannel || dataChannel.readyState !== "open") return;
    const b64 = toB64(new Uint8Array(await activeSnippetBlob.arrayBuffer()));
    const id = crypto.randomUUID();
    const SNIPPET_CHUNK_LEN = 32768;
    const total = Math.max(1, Math.ceil(b64.length / SNIPPET_CHUNK_LEN));
    for (let idx = 0; idx < total; idx++) {
      if (!dataChannel || dataChannel.readyState !== "open") break;
      await waitForBufferDrain(dataChannel);
      const enc = await CryptoLayer.encryptText(JSON.stringify({
        kind: "snippet-chunk",
        id,
        snippetKind: activeSnippetKind,
        sender: currentUser.email,
        mime: activeSnippetMime,
        idx,
        total,
        data: b64.slice(idx * SNIPPET_CHUNK_LEN, (idx + 1) * SNIPPET_CHUNK_LEN)
      }));
      dataChannel.send(enc);
    }
    const snipPass = (prompt("Optional passcode for this snippet (leave blank for none):") || "").trim();
    if (snipPass && dataChannel && dataChannel.readyState === "open") {
      const passHash = await sha256Text(snipPass);
      const envEnc = await CryptoLayer.encryptText(JSON.stringify({
        kind: "passcode-media",
        id,
        snippetKind: activeSnippetKind,
        sender: currentUser.email,
        mime: activeSnippetMime,
        b64,
        passHash
      }));
      dataChannel.send(envEnc);
      addChatMessage({ id, sender: currentUser.email, text: `[Passcode-protected ${activeSnippetKind} snippet sent]`, isMe: true, status: "sent" });
    } else {
      renderSnippetCard({ id, snippetKind: activeSnippetKind, sender: currentUser.email, mime: activeSnippetMime, b64, isMe: true });
    }
    $("snippetRecorderModal")?.classList.add("hidden");
    showToast(`Sent encrypted ${activeSnippetKind} snippet.`);
  });
}

function renderSnippetCard({ id, snippetKind, sender, mime, b64, isMe }) {
  const wrap = document.createElement("div");
  wrap.className = `msg-wrap ${isMe ? "me" : "peer"}`;
  const card = document.createElement("div");
  card.className = "relay-card";
  const hdr = document.createElement("div");
  hdr.className = "relay-card-header";
  hdr.textContent = isMe ? `You • ${snippetKind.toUpperCase()} SNIPPET` : `${getDisplayName(sender)} • ${snippetKind.toUpperCase()} SNIPPET`;
  card.appendChild(hdr);
  const src = `data:${mime || (snippetKind === "video" ? "video/webm" : "audio/webm")};base64,${b64}`;
  if (snippetKind === "video") {
    const vid = document.createElement("video");
    vid.className = "relay-audio-player";
    vid.style.height = "130px";
    vid.controls = true;
    vid.src = src;
    card.appendChild(vid);
  } else {
    const aud = document.createElement("audio");
    aud.className = "relay-audio-player";
    aud.controls = true;
    aud.src = src;
    card.appendChild(aud);
  }
  wrap.appendChild(card);
  $("chatLog").appendChild(wrap);
  $("chatLog").scrollTop = $("chatLog").scrollHeight;
}

if ($("attachAudioSnippetBtn")) {
  $("attachAudioSnippetBtn").addEventListener("click", () => {
    $("attachMenuPopover").classList.add("hidden");
    openSnippetRecorderModal("audio");
  });
}
if ($("attachVideoSnippetBtn")) {
  $("attachVideoSnippetBtn").addEventListener("click", () => {
    $("attachMenuPopover").classList.add("hidden");
    openSnippetRecorderModal("video");
  });
}
if ($("attachPasscodeMsgBtn")) {
  $("attachPasscodeMsgBtn").addEventListener("click", async () => {
    $("attachMenuPopover").classList.add("hidden");
    if (!dataChannel || dataChannel.readyState !== "open" || !CryptoLayer.isReady()) {
      return showToast("Connect to a peer first.");
    }
    const secretText = prompt("Enter the message to send:");
    if (!secretText) return;
    const passcode = (prompt("Optional passcode (3 tries max; leave blank for normal message):") || "").trim();
    const id = crypto.randomUUID();
    if (passcode) {
      const passHash = await sha256Text(passcode);
      const enc = await CryptoLayer.encryptText(JSON.stringify({
        kind: "passcode-msg", id, sender: currentUser.email, text: secretText, passHash, attemptsLeft: 3
      }));
      dataChannel.send(enc);
      addChatMessage({ id, sender: currentUser.email, text: "[Passcode-protected envelope sent]", isMe: true, status: "sent" });
      showToast("Sent passcode-protected envelope (3 tries max).");
    } else {
      const enc = await CryptoLayer.encryptText(JSON.stringify({
        kind: "chat", id, sender: currentUser.email, text: secretText
      }));
      dataChannel.send(enc);
      addChatMessage({ id, sender: currentUser.email, text: secretText, isMe: true, status: "sent" });
      showToast("Sent encrypted message.");
    }
  });
}

if ($("relayVideoRecBtn")) {
  $("relayVideoRecBtn").addEventListener("click", async () => {
    try {
      const stream = await navigator.mediaDevices.getUserMedia({ audio: true, video: true });
      relayVideoMime = MediaRecorder.isTypeSupported("video/webm;codecs=vp8,opus") ? "video/webm;codecs=vp8,opus" : "video/webm";
      relayVideoChunks = [];
      relayVideoB64 = null;
      const rec = new MediaRecorder(stream, { mimeType: relayVideoMime });
      relayVideoRecorder = rec;
      rec.ondataavailable = (ev) => { if (ev.data && ev.data.size > 0) relayVideoChunks.push(ev.data); };
      rec.onstop = async () => {
        stream.getTracks().forEach(t => t.stop());
        const blob = new Blob(relayVideoChunks, { type: relayVideoMime });
        relayVideoB64 = toB64(new Uint8Array(await blob.arrayBuffer()));
        if ($("relayVideoPreview")) {
          $("relayVideoPreview").src = `data:${relayVideoMime};base64,${relayVideoB64}`;
          $("relayVideoPreview").classList.remove("hidden");
        }
      };
      $("relayVideoRecBtn").classList.add("hidden");
      $("relayVideoStopBtn")?.classList.remove("hidden");
      rec.start();
    } catch (err) {
      showToast("Video recording failed: " + err.message);
    }
  });
}
if ($("relayVideoStopBtn")) {
  $("relayVideoStopBtn").addEventListener("click", () => {
    if (relayVideoRecorder && relayVideoRecorder.state !== "inactive") {
      try { relayVideoRecorder.stop(); } catch {}
    }
    $("relayVideoRecBtn")?.classList.remove("hidden");
    $("relayVideoStopBtn").classList.add("hidden");
  });
}

// --- v2.7.80: Group Management, Group Call Roster, Recording & Leave Conference ---
let activeGroupCallParticipants = new Set();
let activeGroupCallId = null;
let activeGroupOriginator = null; // emailLower of the user who originated the multi-party call/connect
let activeGroupRosterGroupId = null;
let groupLivenessTimer = null;
const GROUP_LIVENESS_INTERVAL_MS = 8000;
const pendingGroupFileApprovals = new Map(); // batchId -> { members: Set, accepted: Set, declined: Set, timer, resolve }
const pendingFileAccepts = new Map(); // peerEmailLower -> [{ batchId, offeredCipher, acceptedFileIds, cipherAttest }]
const addedByMeParticipants = new Set(); // emailLower of users added to the current call by this client
let callTerminatedState = false;
let callMediaRecorder = null;
let callRecordingChunks = [];
let callRecordingMime = "audio/webm";
let callRecordingBlob = null;
let isCallRecordingActive = false;


// --- v2.7.129: Authoritative Conference Mesh & Full Debug Controller ---
const ConferenceMesh = (() => {
  const state = {
    conferenceId: null,
    hostEmail: null,
    participants: new Set(), // all lowercased emails including self
    peerStates: new Map(),   // emailLower -> { status: 'invited'|'connecting'|'connected'|'left', lastSeen: number, deviceId: string|null }
    debugRing: []
  };

  function dbg(event, data = {}) {
    const entry = {
      ts: new Date().toISOString(),
      event,
      conferenceId: state.conferenceId,
      self: currentUser?.email ? currentUser.email.toLowerCase() : null,
      participants: Array.from(state.participants),
      ...data
    };
    state.debugRing.push(entry);
    if (state.debugRing.length > 250) state.debugRing.shift();
    ErrorLogger.logAction("MESH_DBG", event, entry);
  }

  function selfEmail() {
    return String(currentUser?.email || "").trim().toLowerCase();
  }

  function getRemotePeers() {
    const me = selfEmail();
    const out = [];
    for (const p of state.participants) {
      if (p && p !== me) out.push(p);
    }
    return out.sort();
  }

  function ensureConferenceId(preferredId = null, host = null) {
    const me = selfEmail();
    if (!state.conferenceId) {
      state.conferenceId = preferredId || `conf-${Date.now().toString(36)}-${Math.random().toString(36).slice(2, 6)}`;
    }
    if (!state.hostEmail) {
      state.hostEmail = String(host || me || "").trim().toLowerCase() || null;
    }
    if (me) {
      state.participants.add(me);
      state.peerStates.set(me, { status: "connected", lastSeen: Date.now(), deviceId: myDeviceId });
    }
    return state.conferenceId;
  }

  function syncUI() {
    const strip = $("conferenceMeshStrip");
    const statusEl = $("conferenceMeshStatus");
    const countEl = $("conferenceMeshCount");
    const peersEl = $("conferenceMeshPeers");
    const remotes = getRemotePeers();

    if (!strip || !statusEl || !countEl || !peersEl) return;
    if (remotes.length === 0) {
      strip.classList.add("hidden");
      peersEl.textContent = "Connected to: —";
      syncConnectionStatusStrip();
      return;
    }

    strip.classList.remove("hidden");
    const connectedCount = remotes.filter(em => {
      const ps = state.peerStates.get(em);
      const isPq = typeof verifiedPqPeers !== "undefined" && verifiedPqPeers.has(em);
      const hasSess = Boolean(peerSessions.get(em)?.dc?.readyState === "open");
      return ps?.status === "connected" || (isPq && hasSess);
    }).length;

    if (remotes.length === 1) {
      const onlyPeer = remotes[0];
      statusEl.textContent = `Peer to Peer Active (${onlyPeer})`;
      countEl.textContent = "1 peer";
      peersEl.textContent = `Connected to: ${onlyPeer}`;
    } else {
      statusEl.textContent = `Conference Call Active (${remotes.join(", ")})`;
      countEl.textContent = `${connectedCount}/${remotes.length} connected`;
      peersEl.textContent = `Connected to: ${remotes.join(", ")}`;
    }

    // Enable Add Contact / Add User buttons whenever at least 1 peer is connected or in mesh
    if ($("addUserTopBtn")) $("addUserTopBtn").disabled = false;
    if ($("addCallUserBtn")) $("addCallUserBtn").disabled = false;

    activeGroupCallId = remotes.length >= 2 ? (state.conferenceId || "active-conf") : null;
    activeGroupOriginator = state.hostEmail;
    activeGroupCallParticipants = new Set(Array.from(state.participants));
    renderGroupRosterAndHighlight();
    syncConnectionStatusStrip();
  }

  function applyRosterSnapshot(msg, source = "signal") {
    const me = selfEmail();
    const incomingId = msg.conferenceId || msg.callId || msg.groupId || null;
    const incomingHost = msg.originator || msg.hostEmail || msg.from || null;
    ensureConferenceId(incomingId, incomingHost);

    const list = Array.isArray(msg.participants) ? msg.participants : [];
    const normalized = new Set(list.map(e => String(e || "").trim().toLowerCase()).filter(Boolean));
    if (me) normalized.add(me);
    if (msg.from) normalized.add(String(msg.from).trim().toLowerCase());

    // Mark departed peers if authoritative snapshot explicitly omits them
    if (msg.authoritative) {
      for (const existing of Array.from(state.participants)) {
        if (existing !== me && !normalized.has(existing)) {
          state.participants.delete(existing);
          state.peerStates.set(existing, { status: "left", lastSeen: Date.now(), deviceId: null });
          closePeerTransport(existing);
        }
      }
    }

    for (const em of normalized) {
      state.participants.add(em);
      const prev = state.peerStates.get(em);
      const nextStatus = em === me ? "connected" : (msg.peerStatuses?.[em] || prev?.status || "invited");
      state.peerStates.set(em, { status: nextStatus, lastSeen: Date.now(), deviceId: prev?.deviceId || null });
    }

    dbg("roster_applied", { source, from: msg.from, authoritative: Boolean(msg.authoritative), count: state.participants.size });
    syncUI();
  }

  function broadcastFullMeshRoster(reason = "update", targetOverride = null) {
    const me = selfEmail();
    if (!me) return;
    const confId = ensureConferenceId();
    const participants = Array.from(state.participants);
    const peerStatuses = {};
    for (const p of participants) {
      peerStatuses[p] = state.peerStates.get(p)?.status || (p === me ? "connected" : "invited");
    }
    const recipients = targetOverride
      ? [String(targetOverride).trim().toLowerCase()]
      : getRemotePeers();
    const cipher = getActiveSelectedCipher();

    dbg("broadcast_roster", { reason, recipients, participants, cipher });
    for (const to of recipients) {
      if (!to || to === me) continue;
      sendSignal({
        type: "conference-roster",
        to,
        from: currentUser.email,
        conferenceId: confId,
        callId: confId,
        originator: state.hostEmail || me,
        participants,
        peerStatuses,
        cipher,
        authoritative: true,
        reason
      });
    }
  }

  async function addContactToActiveConnection(targetEmail) {
    const clean = String(targetEmail || "").trim().toLowerCase();
    const me = selfEmail();
    if (!clean || !isValidEmailAddress(clean)) {
      showToast("Enter a valid email address to add.");
      return false;
    }
    if (clean === me) {
      showToast("You are already in the conference.");
      return false;
    }
    if (!ws || ws.readyState !== WebSocket.OPEN) {
      showToast("Signaling server offline — cannot add contact right now.");
      dbg("add_contact_blocked_ws", { target: clean });
      return false;
    }

    const hadExisting = state.participants.size > 1 || Boolean(activePeerEmail && isPeerConnected(activePeerEmail));
    const confId = ensureConferenceId(activeGroupCallId, activeGroupOriginator || me);
    if (activePeerEmail && activePeerEmail.toLowerCase() !== me) {
      const prevPeer = activePeerEmail.toLowerCase();
      state.participants.add(prevPeer);
      if (!state.peerStates.has(prevPeer)) {
        state.peerStates.set(prevPeer, { status: isPeerConnected(prevPeer) ? "connected" : "invited", lastSeen: Date.now(), deviceId: null });
      }
    }

    state.participants.add(clean);
    state.peerStates.set(clean, { status: "invited", lastSeen: Date.now(), deviceId: null });
    addedByMeParticipants.add(clean);

    const cipher = getActiveSelectedCipher();
    dbg("add_contact_start", { target: clean, hadExisting, existingPeers: getRemotePeers(), cipher });

    // 1. Update all existing peers with the expanded roster so User 2 & User 3 immediately know about each other
    broadcastFullMeshRoster("member-added");

    // 2. Invite the newly added contact with the full roster & active cipher
    sendSignal({
      type: "conference-invite",
      to: clean,
      from: currentUser.email,
      conferenceId: confId,
      callId: confId,
      originator: state.hostEmail || me,
      participants: Array.from(state.participants),
      cipher,
      inCall: Boolean(inCall)
    });

    // 3. Send PQC connect-request tied to this conferenceId (and call-request if currently in a call)
    sendSignal({
      type: "connect-request",
      to: clean,
      from: currentUser.email,
      fromDeviceId: myDeviceId,
      fromDeviceLabel: myDeviceLabel,
      conferenceId: confId,
      callId: confId,
      originator: state.hostEmail || me,
      cipher,
      sentAt: new Date().toISOString()
    });

    if (inCall) {
      await sendCallControl({
        type: "call-request",
        to: clean,
        from: currentUser.email,
        conferenceId: confId,
        callId: confId,
        originator: state.hostEmail || me,
        cipher,
        hasActiveP2p: false,
        sentAt: new Date().toISOString()
      });
    }

    const peerListStr = getRemotePeers().map(getDisplayName).join(", ");
    addSystemMessage(`Conference Call Active — added ${getDisplayName(clean)}. Parties in mesh: You, ${peerListStr}`);
    showToast(`Added ${getDisplayName(clean)} to active conference`, 3500);
    syncUI();
    return true;
  }

  function markPeerConnected(email, deviceId = null) {
    const clean = String(email || "").trim().toLowerCase();
    const me = selfEmail();
    if (!clean) return;
    ensureConferenceId();
    state.participants.add(clean);
    state.peerStates.set(clean, { status: "connected", lastSeen: Date.now(), deviceId });
    markGroupMemberConnected(clean);
    dbg("peer_connected", { peer: clean, deviceId });
    const remotes = getRemotePeers();
    if (remotes.length === 1) {
      addSystemMessage(`Peer to Peer Active (${remotes[0]})`);
    } else if (remotes.length >= 2) {
      addSystemMessage(`Conference Call Active (${remotes.join(", ")})`);
      const isOriginator = !state.hostEmail || state.hostEmail === me;
      if (isOriginator && state.announcementSentForCount !== remotes.length) {
        state.announcementSentForCount = remotes.length;
        const noticeText = `${me || "user"} connected to conference call`;
        const msgId = crypto.randomUUID();
        const payloadObj = { kind: "chat", id: msgId, sender: currentUser.email, text: noticeText, conferenceId: state.conferenceId, isConferenceNotice: true };
        addChatMessage({ id: msgId, sender: currentUser.email, text: noticeText, isMe: true, status: "sent" });
        for (const peer of remotes) {
          const sess = peerSessions.get(peer);
          if (sess?.dc?.readyState === "open" && CryptoLayer.isReady(peer)) {
            CryptoLayer.encryptText(JSON.stringify(payloadObj), peer).then(enc => { try { sess.dc.send(enc); } catch {} }).catch(() => {});
          }
          sendSignal({ type: "group-chat-relay", to: peer, from: currentUser.email, conferenceId: state.conferenceId, payload: payloadObj });
        }
        dbg("originator_conference_notice_sent", { noticeText, remotes });
      }
    }
    syncUI();
    broadcastFullMeshRoster("peer-connected");
  }

  function markPeerLeft(email, reason = "left") {
    const clean = String(email || "").trim().toLowerCase();
    if (!clean) return;
    state.participants.delete(clean);
    state.peerStates.set(clean, { status: "left", lastSeen: Date.now(), deviceId: null });
    activeGroupCallParticipants.delete(clean);
    addedByMeParticipants.delete(clean);
    groupMeshState.connected.delete(clean);
    closePeerTransport(clean);
    dbg("peer_left", { peer: clean, reason });
    const remotes = getRemotePeers();
    if (remotes.length > 0) {
      addSystemMessage(`Conference Call Active — ${getDisplayName(clean)} ${reason}. Remaining: You, ${remotes.map(getDisplayName).join(", ")}`);
    } else {
      addSystemMessage(`Conference ended (${getDisplayName(clean)} ${reason}).`);
    }
    syncUI();
    if (remotes.length > 0) {
      broadcastFullMeshRoster("peer-left");
    }
  }

  function reset() {
    dbg("mesh_reset", { prevCount: state.participants.size });
    state.conferenceId = null;
    state.hostEmail = null;
    state.participants.clear();
    state.peerStates.clear();
    syncUI();
  }

  function getDebugSnapshot() {
    return {
      conferenceId: state.conferenceId,
      hostEmail: state.hostEmail,
      participants: Array.from(state.participants),
      peerStates: Object.fromEntries(state.peerStates.entries()),
      recentEvents: state.debugRing.slice(-30)
    };
  }

  return {
    addContactToActiveConnection,
    applyRosterSnapshot,
    broadcastFullMeshRoster,
    markPeerConnected,
    markPeerLeft,
    getRemotePeers,
    syncUI,
    reset,
    getDebugSnapshot
  };
})();

function getSelectedGroup() {
  return savedGroups.find(g => g.id === activeGroupId) || null;
}

function isGroupOriginator() {
  if (!currentUser?.email || !activeGroupOriginator) return false;
  return String(currentUser.email).trim().toLowerCase() === String(activeGroupOriginator).trim().toLowerCase();
}

function addInlineJoinNotice(userEmail) {
  const clean = String(userEmail || "").trim().toLowerCase();
  if (!clean) return;
  const label = getDisplayName(clean);
  const text = label && label.toLowerCase() !== clean ? `${label} (${clean})` : clean;
  const log = $("chatLog");
  if (!log) return;
  const wrap = document.createElement("div");
  wrap.className = "msg-wrap peer";
  wrap.style.alignSelf = "center";
  wrap.style.maxWidth = "96%";
  const pill = document.createElement("div");
  pill.className = "relay-meta";
  pill.style.padding = "4px 10px";
  pill.style.borderRadius = "10px";
  pill.style.background = "rgba(34,197,94,0.12)";
  pill.style.border = "1px solid rgba(34,197,94,0.35)";
  pill.style.color = "#bbf7d0";
  pill.textContent = `User ${text} has joined the call`;
  wrap.appendChild(pill);
  log.appendChild(wrap);
  log.scrollTop = log.scrollHeight;
  addSystemMessage(`User ${text} has joined the call`);
}

function clearGroupCallStateHard() {
  stopGroupLivenessLoop();
  activeGroupCallId = null;
  activeGroupOriginator = null;
  activeGroupRosterGroupId = null;
  activeGroupCallParticipants.clear();
  addedByMeParticipants.clear();
  for (const [k] of Array.from(peerConnections.entries())) {
    closePeerTransport(k);
  }
  peerSessions.clear();
  if ($("groupConnectedPeers")) $("groupConnectedPeers").innerHTML = "";
  if ($("recordingFlashBanner")) $("recordingFlashBanner").classList.add("hidden");
  updateConferenceDisconnectGuard();
}

function updateConferenceDisconnectGuard() {
  const inConf = Boolean(!callTerminatedState && (activeGroupCallId || activeGroupCallParticipants.size > 0));
  if ($("leaveConferenceBtn")) $("leaveConferenceBtn").classList.toggle("hidden", !inConf);
  if ($("removeCallUserBtn")) $("removeCallUserBtn").classList.toggle("hidden", !(inConf && addedByMeParticipants.size > 0));
  if ($("disconnectBtn")) {
    $("disconnectBtn").disabled = false;
    $("disconnectBtn").title = "Disconnect from the call (other members stay connected)";
  }
}

function stopGroupLivenessLoop() {
  if (groupLivenessTimer) {
    clearInterval(groupLivenessTimer);
    groupLivenessTimer = null;
  }
}

function startGroupLivenessLoop() {
  stopGroupLivenessLoop();
  groupLivenessTimer = setInterval(async () => {
    if (!activeGroupCallId || activeGroupCallParticipants.size === 0) {
      stopGroupLivenessLoop();
      return;
    }
    const meLower = (currentUser?.email || "").toLowerCase();
    const peers = Array.from(activeGroupCallParticipants).filter(e => e !== meLower);
    if (peers.length === 0) return;

    const results = await Promise.all(peers.map(async (email) => {
      const pres = await checkPeerPresence(email);
      const hasSession = peerSessions.has(email) && peerSessions.get(email)?.dc?.readyState === "open";
      const isActivePeer = activePeerEmail && activePeerEmail.toLowerCase() === email && isPeerConnected(email);
      return { email, alive: Boolean(pres.online || hasSession || isActivePeer) };
    }));

    let changed = false;
    for (const r of results) {
      if (!r.alive && activeGroupCallParticipants.has(r.email)) {
        activeGroupCallParticipants.delete(r.email);
        peerSessions.delete(r.email);
        addSystemMessage(`Removed ${getDisplayName(r.email)} from multi-party roster (ping timeout / left).`);
        changed = true;
      }
    }
    if (changed) {
      renderGroupRosterAndHighlight();
      if (isGroupOriginator() && activeGroupCallId) {
        broadcastGroupRosterSync(activeGroupRosterGroupId || activeGroupId);
      }
    }
  }, GROUP_LIVENESS_INTERVAL_MS);
}

function broadcastGroupRosterSync(groupId) {
  const grp = savedGroups.find(g => g.id === groupId) || getSelectedGroup();
  const participants = Array.from(activeGroupCallParticipants);
  const targets = new Set(participants);
  if (grp && Array.isArray(grp.members)) {
    grp.members.forEach(m => targets.add(String(m).toLowerCase()));
  }
  const meLower = (currentUser?.email || "").toLowerCase();
  for (const member of targets) {
    if (!member || member === meLower) continue;
    sendSignal({
      type: "group-call-roster",
      to: member,
      from: currentUser?.email,
      groupId: grp?.id || groupId || null,
      callId: activeGroupCallId,
      originator: activeGroupOriginator,
      participants
    });
  }
}

function renderGroupRosterAndHighlight() {
  const rosterEl = $("groupConnectedPeers");
  const grp = getSelectedGroup();
  const callBtn = $("callGroupBtn");
  const hasGrp = Boolean(grp);
  if ($("pingGroupBtn")) $("pingGroupBtn").classList.toggle("hidden", !hasGrp);
  if ($("viewGroupMembersBtn")) $("viewGroupMembersBtn").classList.toggle("hidden", !hasGrp);
  if ($("renameGroupBtn")) $("renameGroupBtn").classList.toggle("hidden", !hasGrp);
  if ($("deleteGroupBtn")) $("deleteGroupBtn").classList.toggle("hidden", !hasGrp);
  if ($("connectGroupBtn")) $("connectGroupBtn").classList.toggle("hidden", !hasGrp);
  if (callBtn) {
    callBtn.classList.toggle("hidden", !hasGrp);
    callBtn.classList.toggle("group-call-active-highlight", Boolean(inCall && activeGroupCallId));
  }
  if (!rosterEl) return;
  rosterEl.innerHTML = "";

  if (callTerminatedState && groupMeshState.connected.size === 0 && !inCall && !activeGroupCallId) {
    activeGroupCallParticipants.clear();
    stopGroupLivenessLoop();
    updateConferenceDisconnectGuard();
    return;
  }

  const meLower = (currentUser?.email || "").toLowerCase();
  const candidateSet = new Set([
    ...Array.from(activeGroupCallParticipants),
    ...Array.from(groupMeshState.connected)
  ].map(e => String(e || "").trim().toLowerCase()).filter(Boolean));
  for (const [email, info] of peerSessions.entries()) {
    if (info && info.dc && info.dc.readyState === "open") {
      candidateSet.add(email.toLowerCase());
    }
  }
  if (activePeerEmail && isPeerConnected(activePeerEmail)) {
    candidateSet.add(activePeerEmail.toLowerCase());
  }

  const activeNames = Array.from(candidateSet).filter((em) => {
    if (em === meLower) return Boolean(inCall || activeGroupCallId);
    const hasSession = peerSessions.has(em) && peerSessions.get(em)?.dc?.readyState === "open";
    const isActivePeer = activePeerEmail && activePeerEmail.toLowerCase() === em && isPeerConnected(em);
    const pres = onlineContacts.get(em);
    const isOnline = Boolean(pres && pres.online && (Date.now() - pres.ts) < PRESENCE_STALE_MS);
    return Boolean(hasSession || isActivePeer || isOnline || activeGroupCallParticipants.has(em));
  });

  activeGroupCallParticipants = new Set(activeNames);
  if (!inCall && activeNames.length <= 1) {
    activeGroupCallId = null;
    activeGroupOriginator = null;
    stopGroupLivenessLoop();
  }

  activeNames.forEach((email) => {
    const pill = document.createElement("span");
    pill.className = "peer-flash-pill";
    const isOrig = activeGroupOriginator && email === activeGroupOriginator.toLowerCase();
    pill.textContent = `● ${getDisplayName(email)}${isOrig ? " (Host)" : ""}`;
    rosterEl.appendChild(pill);
  });

  if (activeGroupCallId && activeNames.length > 0) {
    startGroupLivenessLoop();
  }
  updateConferenceDisconnectGuard();
}

function syncTargetDisplayForGroup() {
  const grp = getSelectedGroup();
  if (!grp) return;
  if ($("peerEmailInput")) $("peerEmailInput").value = grp.name;
  syncConnectionStatusStrip();
}

if ($("viewGroupMembersBtn")) {
  $("viewGroupMembersBtn").addEventListener("click", () => {
    const grp = getSelectedGroup();
    if (!grp) return showToast("Select a group first.");
    const members = (grp.members || []).map(m => `${getDisplayName(m)} (${m})`).join("\n") || "No members";
    alert(`Group: ${grp.name}\n\nMembers:\n${members}`);
  });
}

if ($("renameGroupBtn")) {
  $("renameGroupBtn").addEventListener("click", async () => {
    const grp = getSelectedGroup();
    if (!grp) return showToast("Select a group first.");
    const nextName = prompt("Enter new group name:", grp.name);
    if (!nextName || !nextName.trim()) return;
    grp.name = nextName.trim();
    await Vault.setLocal("savedGroups", savedGroups).catch(() => {});
    renderGroupsBar();
    syncTargetDisplayForGroup();
    showToast(`Group renamed to "${grp.name}"`);
  });
}

async function broadcastGroupControl(payloadObj) {
  const grp = getSelectedGroup();
  const targets = grp ? (grp.members || []) : [];
  for (const member of targets) {
    if (!currentUser || member.toLowerCase() === currentUser.email.toLowerCase()) continue;
    sendSignal({ ...payloadObj, to: member, from: currentUser.email });
  }
  await broadcastEncryptedControlToPeers(payloadObj).catch(() => {});
}

if ($("recordCallBtn")) {
  $("recordCallBtn").addEventListener("click", async () => {
    if (!inCall) return showToast("Start a call before recording.");
    if (!isCallRecordingActive) {
      try {
        const stream = localStream || (await navigator.mediaDevices.getUserMedia({ audio: true, video: videoEnabled }));
        const hasVid = stream.getVideoTracks().length > 0;
        callRecordingMime = hasVid
          ? (MediaRecorder.isTypeSupported("video/webm;codecs=vp8,opus") ? "video/webm;codecs=vp8,opus" : "video/webm")
          : (MediaRecorder.isTypeSupported("audio/webm;codecs=opus") ? "audio/webm;codecs=opus" : "audio/webm");
        callRecordingChunks = [];
        const rec = new MediaRecorder(stream, { mimeType: callRecordingMime });
        callMediaRecorder = rec;
        rec.ondataavailable = (ev) => { if (ev.data && ev.data.size > 0) callRecordingChunks.push(ev.data); };
        rec.onstop = () => {
          callRecordingBlob = new Blob(callRecordingChunks, { type: callRecordingMime });
          const url = URL.createObjectURL(callRecordingBlob);
          if (hasVid && $("callRecordingVideoPreview")) {
            $("callRecordingVideoPreview").src = url;
            $("callRecordingVideoPreview").classList.remove("hidden");
          } else if ($("callRecordingAudioPreview")) {
            $("callRecordingAudioPreview").src = url;
            $("callRecordingAudioPreview").classList.remove("hidden");
          }
          $("callRecordingModal")?.classList.remove("hidden");
        };
        rec.start();
        isCallRecordingActive = true;
        $("recordCallBtn").textContent = "■ Stop Rec";
        $("recordingFlashBanner")?.classList.remove("hidden");
        await broadcastGroupControl({ kind: "call-recording-state", recording: true, by: currentUser?.email });
        addSystemMessage("recording");
      } catch (err) {
        showToast("Recording failed: " + err.message);
      }
    } else {
      isCallRecordingActive = false;
      $("recordCallBtn").textContent = "● Record";
      $("recordingFlashBanner")?.classList.add("hidden");
      try { callMediaRecorder?.stop(); } catch {}
      await broadcastGroupControl({ kind: "call-recording-state", recording: false, by: currentUser?.email });
    }
  });
}

if ($("discardCallRecordingBtn")) {
  $("discardCallRecordingBtn").addEventListener("click", () => {
    callRecordingBlob = null;
    $("callRecordingModal")?.classList.add("hidden");
    showToast("Call recording discarded.");
  });
}

if ($("saveShareCallRecordingBtn")) {
  $("saveShareCallRecordingBtn").addEventListener("click", async () => {
    if (!callRecordingBlob) return;
    const ext = callRecordingMime.includes("video") ? "webm" : "ogg";
    const fname = `secure-comm-recording-${Date.now()}.${ext}`;
    if (chrome.downloads && typeof chrome.downloads.download === "function") {
      await saveBlobWithChromeDownloads(callRecordingBlob, fname).catch(() => {});
    }
    const b64 = toB64(new Uint8Array(await callRecordingBlob.arrayBuffer()));
    await broadcastGroupControl({
      kind: "call-recording-offer",
      recordingId: crypto.randomUUID(),
      fileName: fname,
      mime: callRecordingMime,
      b64
    });
    $("callRecordingModal")?.classList.add("hidden");
    showToast("Recording saved and offered to group participants.");
  });
}

async function inviteEmailToMultipartyCall(email) {
  const clean = String(email || "").trim().toLowerCase();
  if (!clean || !clean.includes("@")) return showToast("Select a valid contact.");
  const meLower = (currentUser?.email || "").toLowerCase();
  if (clean === meLower) return showToast("You are already in the call.");

  callTerminatedState = false;
  if (!activeGroupCallId) {
    activeGroupCallId = `call-${Date.now().toString(36)}`;
    activeGroupOriginator = meLower;
    activeGroupCallParticipants.add(meLower);
  }
  addedByMeParticipants.add(clean);
  activeGroupCallParticipants.add(clean);
  inCall = true;
  if ($("videoStage")) $("videoStage").classList.remove("hidden");
  if ($("disconnectBtn")) $("disconnectBtn").classList.remove("hidden");
  syncCallButtonsUI();
  renderGroupRosterAndHighlight();

  const activeCipher = CryptoLayer.getFileCipher ? CryptoLayer.getFileCipher() : "ML-KEM-1024+AES-GCM-256";
  const sentAt = new Date().toISOString();
  sendSignal({
    type: "group-call-roster",
    to: clean,
    from: currentUser?.email,
    groupId: activeGroupRosterGroupId || activeGroupId,
    callId: activeGroupCallId,
    originator: activeGroupOriginator,
    cipher: activeCipher,
    participants: Array.from(activeGroupCallParticipants)
  });
  sendSignal({
    type: "call-request",
    to: clean,
    from: currentUser?.email,
    callId: activeGroupCallId,
    originator: activeGroupOriginator,
    cipher: activeCipher,
    hasActiveP2p: false,
    sentAt
  });
  broadcastGroupRosterSync(activeGroupRosterGroupId || activeGroupId);
  addInlineJoinNotice(clean);
  showToast(`Invited ${getDisplayName(clean)} to the call (cipher synced: ${activeCipher}).`);
}

async function addUserToMultipartyCall() {
  const meLower = (currentUser?.email || "").toLowerCase();
  const candidates = getAllKnownContactEmails().filter(e => e !== meLower && !activeGroupCallParticipants.has(e));
  if (candidates.length === 0) {
    return showToast("No additional saved contacts available to add.");
  }
  const modal = $("addCallUserModal");
  const list = $("addCallUserList");
  if (!modal || !list) {
    return inviteEmailToMultipartyCall(candidates[0]);
  }
  list.innerHTML = "";
  candidates.forEach((email, idx) => {
    const row = document.createElement("label");
    row.className = "contact-pick-row";
    const chk = document.createElement("input");
    chk.type = "checkbox";
    chk.value = email;
    if (idx === 0) chk.checked = true;
    const info = document.createElement("div");
    info.className = "contact-pick-info";
    const nm = document.createElement("span");
    nm.className = "contact-pick-name";
    nm.textContent = getDisplayName(email);
    const em = document.createElement("span");
    em.className = "contact-pick-email";
    em.textContent = email;
    info.append(nm, em);
    row.append(chk, info);
    list.appendChild(row);
  });
  modal.classList.remove("hidden");
  $("cancelAddCallUserBtn").onclick = () => modal.classList.add("hidden");
  $("confirmAddCallUserBtn").onclick = async () => {
    const chosen = Array.from(list.querySelectorAll('input[type="checkbox"]:checked')).map(el => el.value.toLowerCase());
    modal.classList.add("hidden");
    for (const email of chosen) {
      await inviteEmailToMultipartyCall(email);
    }
  };
}
if ($("addUserTopBtn")) $("addUserTopBtn").addEventListener("click", addUserToMultipartyCall);
if ($("addCallUserBtn")) {
  $("addCallUserBtn").addEventListener("click", addUserToMultipartyCall);
}
if (false && $("addCallUserBtn")) {
  $("addCallUserBtn").addEventListener("click", async () => {
    const input = prompt("Enter email address of the user to add to the call:");
    const email = String(input || "").trim().toLowerCase();
    if (!email || !email.includes("@")) return showToast("Enter a valid email address.");
    const meLower = (currentUser?.email || "").toLowerCase();
    if (email === meLower) return showToast("You are already in the call.");
    callTerminatedState = false;
    if (!activeGroupCallId) {
      activeGroupCallId = `call-${Date.now().toString(36)}`;
      activeGroupOriginator = meLower;
      activeGroupCallParticipants.add(meLower);
    }
    addedByMeParticipants.add(email);
    activeGroupCallParticipants.add(email);
    inCall = true;
    syncCallButtonsUI();
    renderGroupRosterAndHighlight();
    const sentAt = new Date().toISOString();
    sendSignal({
      type: "group-call-roster",
      to: email,
      from: currentUser?.email,
      groupId: activeGroupRosterGroupId || activeGroupId,
      callId: activeGroupCallId,
      originator: activeGroupOriginator,
      participants: Array.from(activeGroupCallParticipants)
    });
    sendSignal({
      type: "call-request",
      to: email,
      from: currentUser?.email,
      callId: activeGroupCallId,
      originator: activeGroupOriginator,
      hasActiveP2p: false,
      sentAt
    });
    addInlineJoinNotice(email);
    showToast(`Invited ${getDisplayName(email)} to the call.`);
  });
}

if ($("removeCallUserBtn")) {
  $("removeCallUserBtn").addEventListener("click", async () => {
    const list = Array.from(addedByMeParticipants);
    if (list.length === 0) return showToast("You have not added any users to remove.");
    const pick = prompt(`Enter email to remove from call:\n${list.join("\n")}`, list[0]);
    const target = String(pick || "").trim().toLowerCase();
    if (!target || !addedByMeParticipants.has(target)) return showToast("User not in your added list.");
    addedByMeParticipants.delete(target);
    activeGroupCallParticipants.delete(target);
    peerSessions.delete(target);
    renderGroupRosterAndHighlight();
    sendSignal({ type: "group-call-removed", to: target, from: currentUser?.email, target, callId: activeGroupCallId });
    for (const peer of activeGroupCallParticipants) {
      if (peer === (currentUser?.email || "").toLowerCase()) continue;
      sendSignal({ type: "group-call-removed", to: peer, from: currentUser?.email, target, callId: activeGroupCallId });
    }
    showToast(`Removed ${getDisplayName(target)} from the call.`);
    addSystemMessage(`Removed ${getDisplayName(target)} from the call.`);
  });
}

if (false && $("endMultipartyBtn")) {
  $("endMultipartyBtn").addEventListener("click", async () => {
    if (!isGroupOriginator()) return showToast("Only the call originator can end the multi-party call.");
    const meLower = (currentUser?.email || "").toLowerCase();
    const targets = new Set(Array.from(activeGroupCallParticipants));
    const grp = getSelectedGroup();
    if (grp && Array.isArray(grp.members)) grp.members.forEach(m => targets.add(String(m).toLowerCase()));
    for (const member of targets) {
      if (!member || member === meLower) continue;
      sendSignal({ type: "group-call-terminate", to: member, from: currentUser?.email, callId: activeGroupCallId, groupId: grp?.id || activeGroupRosterGroupId });
    }
    callTerminatedState = true;
    await terminateAllConnections(false, true);
    clearGroupCallStateHard();
    showToast("Multi-party call ended for all users.");
  });
}

if ($("leaveConferenceBtn")) {
  $("leaveConferenceBtn").addEventListener("click", async () => {
    const meLower = (currentUser?.email || "").toLowerCase();
    const targets = new Set(Array.from(activeGroupCallParticipants));
    const grp = getSelectedGroup();
    if (grp && Array.isArray(grp.members)) grp.members.forEach(m => targets.add(String(m).toLowerCase()));
    for (const member of targets) {
      if (!member || member === meLower) continue;
      sendSignal({ type: "conference-leave", to: member, from: currentUser?.email, deviceId: myDeviceId, groupId: grp?.id || activeGroupRosterGroupId });
    }
    callTerminatedState = true;
    clearGroupCallStateHard();
    await endActiveCallMedia(false);
    showToast("You left the conference call.");
  });
}

import { CryptoLayer } from "./crypto-hook.js";
import {
  DEFAULT_SIGNALING_URL,
  EXTENSION_VERSION,
  GITHUB_DOWNLOAD_URL,
  GITHUB_RELEASES_API
} from "./config.js";

let ws = null, pc = null, dataChannel = null, localStream = null;
let intentionalWsClose = false;
let wsReconnectTimer = null;
let wsReconnectDelay = 1500;
let p2pHeartbeatTimer = null;
let p2pDisconnectTimer = null;
let lastPeerActivityTs = 0;
const P2P_PING_INTERVAL_MS = 4000;
const P2P_TIMEOUT_MS = 10000;
let currentUser = null, activePeerEmail = null;
let pendingIceCandidates = [];
let isMuted = false, videoEnabled = false;
let pendingConsent = null;
let typingTimer = null, remoteTypingTimer = null;
let permState = { micAllowed: false, camAllowed: false };
let hardwareState = { hasMic: false, hasCam: false };

let nicknames = {};
let callHistory = [];
let importedContacts = [];
let activeSessionId = null;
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

async function handlePopOutOrDock() {
  if (!isStandaloneWindow) {
    // Pop out from Side Panel into a standalone movable/resizable window
    const wasLoggedIn = Boolean(currentUser);
    await terminateAllConnections(true);
    closeSignalingSocket();

    const targetUrl = chrome.runtime.getURL(`sidepanel.html?mode=window${wasLoggedIn ? "&autoLogin=1" : ""}`);
    try {
      const { standaloneBounds } = await chrome.storage.local.get(["standaloneBounds"]);
      const createOpts = {
        url: targetUrl,
        type: "popup",
        width: Math.max(360, standaloneBounds?.width || 440),
        height: Math.max(500, standaloneBounds?.height || 740),
        focused: true
      };
      if (
        typeof standaloneBounds?.left === "number" &&
        typeof standaloneBounds?.top === "number" &&
        standaloneBounds.left >= -2000 &&
        standaloneBounds.top >= -2000
      ) {
        createOpts.left = standaloneBounds.left;
        createOpts.top = standaloneBounds.top;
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
      // Fallback to background service worker if direct call fails
      chrome.runtime.sendMessage({ type: "OPEN_STANDALONE_WINDOW", autoLogin: wasLoggedIn }, (res) => {
        if (res?.ok) {
          setTimeout(() => window.close(), 120);
        } else {
          showToast("Pop Out failed: " + (res?.error || err.message));
          addSystemMessage("Pop Out failed: " + (res?.error || err.message));
        }
      });
    }
  } else {
    // Dock back to Chrome Side Panel
    const wasLoggedIn = Boolean(currentUser);
    if (wasLoggedIn) {
      await chrome.storage.local.set({ autoResumeOnce: true });
    }
    await terminateAllConnections(true);
    closeSignalingSocket();
    try {
      const normalWin = await chrome.windows.getLastFocused({ windowTypes: ["normal"] });
      if (normalWin && chrome.sidePanel && chrome.sidePanel.open) {
        await chrome.sidePanel.open({ windowId: normalWin.id });
      }
    } catch {
      // If no normal browser window is open, user can reopen from toolbar
    }
    window.close();
  }
}

$("popOutBtn").addEventListener("click", handlePopOutOrDock);

// Auto-resume session when switching between Side Panel and Standalone Window
chrome.storage.local.get(["savedUser", "autoResumeOnce"], async (res) => {
  if ((shouldAutoLogin || res.autoResumeOnce) && res.savedUser) {
    if (res.autoResumeOnce) {
      await chrome.storage.local.remove("autoResumeOnce");
    }
    currentUser = res.savedUser;
    enterApp();
  }
});


chrome.storage.local.get(["savedServerUrl", "permState", "nicknames", "callHistory", "importedContacts"], (res) => {
  const isLegacyLocal =
    !res.savedServerUrl ||
    res.savedServerUrl === "ws://localhost:8080" ||
    res.savedServerUrl === "ws://10.0.1.200:8080";
  if (!isLegacyLocal) {
    $("serverUrl").value = res.savedServerUrl;
  } else {
    $("serverUrl").value = DEFAULT_SIGNALING_URL;
    chrome.storage.local.set({ savedServerUrl: DEFAULT_SIGNALING_URL });
  }
  if (res.permState) permState = res.permState;
  if (res.nicknames) nicknames = res.nicknames;
  if (res.callHistory) callHistory = res.callHistory;
  if (res.importedContacts) importedContacts = res.importedContacts;
});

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

  // Never keep permission enabled for hardware that does not exist
  if (!hardwareState.hasMic) permState.micAllowed = false;
  if (!hardwareState.hasCam) permState.camAllowed = false;

  // Hide/disable Mic/Cam button if neither device exists
  if (!hardwareState.hasMic && !hardwareState.hasCam) {
    $("permBtn").title = "No microphone or camera detected on this device";
  } else {
    $("permBtn").title = "Manage Microphone & Camera access";
  }

  // Hide Request Video button if no camera is present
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
}

// --- Collapsible Menu Bar ---
$("menuToggleBtn").addEventListener("click", () => {
  $("menuBar").classList.toggle("hidden");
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

function getDisplayName(email) {
  if (!email) return "";
  const key = email.toLowerCase();
  return nicknames[key] && nicknames[key].trim() ? nicknames[key].trim() : email;
}

function sendSignal(payload) {
  if (ws && ws.readyState === WebSocket.OPEN) {
    ws.send(JSON.stringify(payload));
  }
}

// --- History Persistence ---
async function persistHistory() {
  await chrome.storage.local.set({ nicknames, callHistory, importedContacts });
  renderHistoryChips();
  renderCallHistoryModal();
}

async function startHistorySession(email, mode) {
  await closeAllOpenSessions();
  const id = crypto.randomUUID();
  activeSessionId = id;
  callHistory.unshift({
    id,
    email: email.toLowerCase(),
    mode,
    startTime: formatDateTime(new Date()),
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
    await persistHistory();
  }
}

async function closeAllOpenSessions() {
  let changed = false;
  const nowStr = formatDateTime(new Date());
  callHistory.forEach(entry => {
    if (entry.endTime === null) {
      entry.endTime = nowStr;
      changed = true;
    }
  });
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
    container.innerHTML = '<span class="status-text" style="font-size:11px;">No contacts yet — click Import Contacts or connect to a Gmail address.</span>';
    return;
  }

  orderedEmails.forEach(email => {
    const chip = document.createElement("span");
    const connected = isPeerConnected(email);
    chip.className = connected ? "chip connected" : "chip";

    if (connected) {
      const dot = document.createElement("span");
      dot.className = "chip-dot";
      chip.appendChild(dot);
    }

    const nameSpan = document.createElement("span");
    nameSpan.className = "chip-name";
    nameSpan.textContent = getDisplayName(email);
    nameSpan.title = connected ? `Connected to ${email}` : `${email} — Click to connect`;
    nameSpan.onclick = () => {
      $("peerEmailInput").value = email;
      requestPqcConnection();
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

function renderCallHistoryModal() {
  const list = $("callHistoryList");
  list.innerHTML = "";
  if (callHistory.length === 0) {
    list.innerHTML = '<div class="status-text">No calls or connections recorded yet.</div>';
    return;
  }
  callHistory.forEach(item => {
    const div = document.createElement("div");
    div.className = "log-item";

    const displayName = getDisplayName(item.email);
    const nameLine = displayName !== item.email ? `${displayName} (${item.email})` : item.email;
    const isOpen = item.endTime === null;

    div.innerHTML = `
      <div class="log-top">
        <span class="log-peer">${nameLine}</span>
        ${isOpen ? '<span class="badge-open">open call</span>' : `<span class="log-sub">${item.mode}</span>`}
      </div>
      <div class="log-sub">Connected: ${item.startTime}</div>
      <div class="log-sub">Ended: ${isOpen ? "open call" : item.endTime}</div>
    `;
    list.appendChild(div);
  });
}

$("openLogBtn").addEventListener("click", () => {
  renderCallHistoryModal();
  $("historyModal").classList.remove("hidden");
});
$("closeHistoryModalBtn").addEventListener("click", () => $("historyModal").classList.add("hidden"));

$("exportHistoryBtn").addEventListener("click", () => {
  const data = JSON.stringify({ nicknames, callHistory }, null, 2);
  const blob = new Blob([data], { type: "application/json" });
  const url = URL.createObjectURL(blob);
  const a = document.createElement("a");
  a.href = url;
  a.download = "p2p-comm-history.json";
  a.click();
  URL.revokeObjectURL(url);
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
  if (!banner) return;

  if (activePeerEmail && isPeerConnected(activePeerEmail)) {
    const display = getDisplayName(activePeerEmail);
    const label =
      display.toLowerCase() !== activePeerEmail.toLowerCase()
        ? `${display} (${activePeerEmail})`
        : activePeerEmail;
    textEl.textContent = `Connected to ${label}`;
    textEl.title = `Secure connection active with ${label}`;
    const suite = CryptoLayer.getSuite() || "Secured";
    suiteEl.textContent = suite.split(" ")[0]; // e.g., ML-KEM-768 or ECDH-P384
    banner.classList.remove("hidden");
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
  wrap.querySelector(".msg").textContent = `${newText} (edited)`;
}

function applyMessageRecall(id) {
  const wrap = document.querySelector(`.msg-wrap[data-msg-id="${id}"]`);
  if (!wrap) return;
  const bubble = wrap.querySelector(".msg");
  bubble.textContent = "Message recalled";
  bubble.classList.add("recalled");
  const actions = wrap.querySelector(".msg-actions");
  if (actions) actions.remove();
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
  await chrome.storage.local.set({ permState });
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
  await chrome.storage.local.set({ permState });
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

function startP2pWatchdog() {
  stopP2pWatchdog();
  lastPeerActivityTs = Date.now();
  p2pHeartbeatTimer = setInterval(async () => {
    const dcOpen = dataChannel && dataChannel.readyState === "open";
    const pcBroken = !pc || pc.connectionState === "failed" || pc.connectionState === "closed";
    if (!dcOpen || !CryptoLayer.isReady() || pcBroken) {
      stopP2pWatchdog();
      await terminateAllConnections(false);
      addSystemMessage("Secure connection lost. Torn down.");
      return;
    }

    if (Date.now() - lastPeerActivityTs > P2P_TIMEOUT_MS) {
      stopP2pWatchdog();
      await terminateAllConnections(false);
      addSystemMessage("Peer unresponsive (heartbeat timeout). Connection torn down.");
      showToast("Peer disconnected — secure session ended.");
      return;
    }

    try {
      const pingPayload = JSON.stringify({ kind: "ping", ts: Date.now() });
      dataChannel.send(await CryptoLayer.encryptText(pingPayload));
    } catch {
      stopP2pWatchdog();
      await terminateAllConnections(false);
      addSystemMessage("Secure channel send failed. Connection torn down.");
    }
  }, P2P_PING_INTERVAL_MS);
}

// --- Terminate All Open Connections ---
async function terminateAllConnections(notifyPeer = true) {
  stopP2pWatchdog();
  if (notifyPeer && activePeerEmail) {
    sendSignal({ type: "hangup", to: activePeerEmail, from: currentUser?.email });
  }
  if (localStream) {
    localStream.getTracks().forEach(t => t.stop());
    localStream = null;
  }
  if (dataChannel) {
    try { dataChannel.close(); } catch {}
    dataChannel = null;
  }
  if (pc) {
    try { pc.close(); } catch {}
    pc = null;
  }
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
  CryptoLayer.reset();
  updatePqcIndicator(false);
  await closeAllOpenSessions();
}

async function forceReloadExtension() {
  await terminateAllConnections(true);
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
    currentUser = res.profile;
    await chrome.storage.local.set({ savedUser: currentUser, savedServerUrl: $("serverUrl").value.trim() });
    enterApp();
  });
});

$("bioUnlockBtn").addEventListener("click", async () => {
  const { savedUser, bioCredId } = await chrome.storage.local.get(["savedUser", "bioCredId"]);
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
          user: { id: new TextEncoder().encode(savedUser.email), name: savedUser.email, displayName: savedUser.name || savedUser.email },
          pubKeyCredParams: [
            { type: "public-key", alg: -7 },   // ES256
            { type: "public-key", alg: -257 }  // RS256
          ],
          authenticatorSelection: { authenticatorAttachment: "platform", userVerification: "required" }
        }
      });
      await chrome.storage.local.set({ bioCredId: Array.from(new Uint8Array(cred.rawId)) });
    } else {
      await navigator.credentials.get({
        publicKey: {
          challenge: crypto.getRandomValues(new Uint8Array(32)),
          allowCredentials: [{ type: "public-key", id: new Uint8Array(bioCredId) }],
          userVerification: "required"
        }
      });
    }
    currentUser = savedUser;
    await chrome.storage.local.set({ savedServerUrl: $("serverUrl").value.trim() });
    enterApp();
  } catch (err) {
    $("authStatus").textContent = "Biometric failed: " + err.message;
  }
});

$("logoutBtn").addEventListener("click", async () => {
  await terminateAllConnections(true);
  closeSignalingSocket();
  activePeerEmail = null;
  $("appSection").classList.add("hidden");
  $("authSection").classList.remove("hidden");
  $("chatLog").innerHTML = "";
  $("signalLog").innerHTML = "";
});

window.addEventListener("beforeunload", () => {
  if (activePeerEmail) {
    sendSignal({ type: "hangup", to: activePeerEmail, from: currentUser?.email });
  }
  closeAllOpenSessions();
});

// --- Signaling ---
async function enterApp() {
  $("authSection").classList.add("hidden");
  $("appSection").classList.remove("hidden");
  $("userEmail").textContent = currentUser.email;
  updatePqcIndicator(false);

  await detectHardware();

  const stored = await chrome.storage.local.get(["nicknames", "callHistory", "importedContacts"]);
  if (stored.nicknames) nicknames = stored.nicknames;
  if (stored.callHistory) callHistory = stored.callHistory;
  if (stored.importedContacts) importedContacts = stored.importedContacts;
  renderHistoryChips();

  connectSignaling();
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
    try { ws.close(); } catch {}
    ws = null;
  }
}

function connectSignaling() {
  if (!currentUser) return;
  if (wsReconnectTimer) {
    clearTimeout(wsReconnectTimer);
    wsReconnectTimer = null;
  }
  intentionalWsClose = false;
  const url = $("serverUrl").value.trim() || DEFAULT_SIGNALING_URL;
  ws = new WebSocket(url);

  ws.onopen = () => {
    wsReconnectDelay = 1500;
    $("connDot").classList.add("online");
    sendSignal({ type: "register", email: currentUser.email });
    addSystemMessage(`Connected to signaling server (v${EXTENSION_VERSION}).`);
  };

  ws.onmessage = async (event) => handleSignal(JSON.parse(event.data));

  ws.onclose = async () => {
    $("connDot").classList.remove("online");
    if (intentionalWsClose || !currentUser) return;
    addSystemMessage(`Signaling disconnected. Reconnecting in ${Math.round(wsReconnectDelay / 1000)}s...`);
    wsReconnectTimer = setTimeout(() => {
      wsReconnectDelay = Math.min(wsReconnectDelay * 2, 15000);
      connectSignaling();
    }, wsReconnectDelay);
  };

  ws.onerror = () => {
    // onclose will handle automatic reconnection
  };
}

// --- WebRTC with Insertable Streams ---
async function flushPendingIceCandidates() {
  if (!pc || !pc.remoteDescription) return;
  const queued = pendingIceCandidates.splice(0, pendingIceCandidates.length);
  for (const cand of queued) {
    try {
      await pc.addIceCandidate(new RTCIceCandidate(cand));
    } catch {
      // Ignore stale candidates if peer connection state changed
    }
  }
}

function createPeerConnection(peerEmail) {
  if (pc) pc.close();
  pendingIceCandidates = [];
  activePeerEmail = peerEmail;
  pc = new RTCPeerConnection({ ...STUN_CONFIG, encodedInsertableStreams: true });

  pc.onicecandidate = (e) => {
    if (e.candidate) {
      sendSignal({ type: "ice", to: peerEmail, from: currentUser.email, candidate: e.candidate });
    }
  };
  const handlePeerDropState = async (state) => {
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
          if (pc && (pc.connectionState === "disconnected" || pc.iceConnectionState === "disconnected")) {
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

  pc.onconnectionstatechange = () => {
    if (pc) handlePeerDropState(pc.connectionState);
  };
  pc.oniceconnectionstatechange = () => {
    if (pc) handlePeerDropState(pc.iceConnectionState);
  };
  pc.ontrack = (e) => {
    CryptoLayer.attachReceiverTransform(e.receiver);
    $("videoStage").classList.remove("hidden");
    $("remoteVideo").srcObject = e.streams[0];
    if (e.track.kind === "video") {
      $("audioOnlyPlaceholder").classList.add("hidden");
      $("remoteVideo").classList.remove("hidden");
      upgradeActiveSessionMode("Video Call");
    }
  };
  pc.ondatachannel = (e) => setupDataChannel(e.channel);
}

function setupDataChannel(dc, modeLabel = "Chat") {
  dataChannel = dc;
  dataChannel.onopen = async () => {
    addSystemMessage(`Secure PQC connection open with ${getDisplayName(activePeerEmail)}`);
    startP2pWatchdog();
    updateActiveConnectionBanner();
    if (!activeSessionId) {
      await startHistorySession(activePeerEmail, modeLabel);
    }
    const input = $("msgInput");
    if (input) input.focus();
  };
  dataChannel.onclose = async () => {
    await terminateAllConnections(false);
    addSystemMessage("P2P connection closed.");
  };
  dataChannel.onerror = async () => {
    await terminateAllConnections(false);
    addSystemMessage("P2P connection error. Torn down.");
  };
  dataChannel.onmessage = async (e) => {
    if (!CryptoLayer.isReady()) return;
    let data;
    try {
      const raw = await CryptoLayer.decryptText(e.data);
      data = JSON.parse(raw);
    } catch {
      return;
    }

    lastPeerActivityTs = Date.now();

    if (data.kind === "ping") {
      try {
        const pongPayload = JSON.stringify({ kind: "pong", ts: data.ts });
        if (dataChannel && dataChannel.readyState === "open") {
          dataChannel.send(await CryptoLayer.encryptText(pongPayload));
        }
      } catch {}
      return;
    }
    if (data.kind === "pong") {
      return;
    }

    if (data.kind === "chat") {
      $("typingIndicator").classList.add("hidden");
      addChatMessage({ id: data.id, sender: data.sender, text: data.text, isMe: false });
    } else if (data.kind === "typing") {
      $("typingUser").textContent = `${getDisplayName(data.sender)} is typing`;
      $("typingIndicator").classList.remove("hidden");
      clearTimeout(remoteTypingTimer);
      remoteTypingTimer = setTimeout(() => $("typingIndicator").classList.add("hidden"), 2500);
    } else if (data.kind === "edit") {
      applyMessageEdit(data.id, data.text);
    } else if (data.kind === "recall") {
      applyMessageRecall(data.id);
    }
  };
}

// --- Connection & Call Requests ---
function requestPqcConnection() {
  const peerEmail = $("peerEmailInput").value.trim();
  if (!peerEmail) return addSystemMessage("Enter a friend's Gmail address first.");
  activePeerEmail = peerEmail;
  sendSignal({ type: "connect-request", to: peerEmail, from: currentUser.email });
  addSystemMessage(`Requesting Secure PQC connection with ${getDisplayName(peerEmail)}...`);
}

async function openPqcTextOffer(peerEmail) {
  createPeerConnection(peerEmail);
  setupDataChannel(pc.createDataChannel("chat"), "Chat");

  const pqcInit = await CryptoLayer.createHandshakeInit();
  const offer = await pc.createOffer();
  await pc.setLocalDescription(offer);
  sendSignal({ type: "offer", to: peerEmail, from: currentUser.email, offer, mode: "text", pqcInit });
}

async function requestAudioCall() {
  const peerEmail = $("peerEmailInput").value.trim();
  if (!peerEmail) return addSystemMessage("Enter a friend's Gmail address first.");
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
  createPeerConnection(peerEmail);
  setupDataChannel(pc.createDataChannel("chat"), "Audio Call");
  await startHistorySession(peerEmail, "Audio Call");

  $("videoStage").classList.remove("hidden");
  $("audioOnlyPlaceholder").classList.remove("hidden");
  $("remoteVideo").classList.add("hidden");
  $("localVideo").classList.add("hidden");
  videoEnabled = false;
  $("camBtn").textContent = "Request Video";

  if (hardwareState.hasMic && permState.micAllowed) {
    try {
      localStream = await navigator.mediaDevices.getUserMedia({ audio: true, video: false });
      localStream.getTracks().forEach(t => {
        const sender = pc.addTrack(t, localStream);
        CryptoLayer.attachSenderTransform(sender);
      });
    } catch {
      addSystemMessage("Mic unavailable — joining audio receive-only.");
    }
  }
  const pqcInit = await CryptoLayer.createHandshakeInit();
  const offer = await pc.createOffer({ offerToReceiveAudio: true, offerToReceiveVideo: true });
  await pc.setLocalDescription(offer);
  sendSignal({ type: "offer", to: peerEmail, from: currentUser.email, offer, mode: "audio", pqcInit });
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
    const sender = pc.addTrack(videoTrack, localStream);
    CryptoLayer.attachSenderTransform(sender);
    videoEnabled = true;
    $("camBtn").textContent = "Video On";
    await upgradeActiveSessionMode("Video Call");

    if (renegotiate) {
      const offer = await pc.createOffer();
      await pc.setLocalDescription(offer);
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
      // Automatically notify caller that audio capabilities are not available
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
      // Automatically notify caller that camera capabilities are not available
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

    let pqcResp = null;
    if (msg.pqcInit) {
      try {
        pqcResp = await CryptoLayer.respondHandshake(msg.pqcInit);
        updatePqcIndicator(true);
      } catch (err) {
        addSystemMessage("Encryption handshake failed: " + err.message);
        return;
      }
    }

    if (msg.mode !== "video-upgrade") {
      createPeerConnection(msg.from);
      if (msg.mode === "audio") {
        await startHistorySession(msg.from, "Audio Call");
        $("videoStage").classList.remove("hidden");
        $("audioOnlyPlaceholder").classList.remove("hidden");
        if (hardwareState.hasMic && permState.micAllowed) {
          try {
            localStream = await navigator.mediaDevices.getUserMedia({ audio: true, video: false });
            localStream.getTracks().forEach(t => {
              const sender = pc.addTrack(t, localStream);
              CryptoLayer.attachSenderTransform(sender);
            });
          } catch {}
        }
      }
    }
    await pc.setRemoteDescription(new RTCSessionDescription(msg.offer));
    await flushPendingIceCandidates();
    const answer = await pc.createAnswer();
    await pc.setLocalDescription(answer);
    sendSignal({ type: "answer", to: msg.from, from: currentUser.email, answer, pqcResp });
  } else if (msg.type === "answer" && pc) {
    if (msg.pqcResp) {
      try {
        await CryptoLayer.finalizeHandshake(msg.pqcResp);
        updatePqcIndicator(true);
      } catch (err) {
        addSystemMessage("Encryption handshake failed: " + err.message);
        return;
      }
    }
    await pc.setRemoteDescription(new RTCSessionDescription(msg.answer));
    await flushPendingIceCandidates();
  } else if (msg.type === "ice") {
    if (pc && pc.remoteDescription) {
      try {
        await pc.addIceCandidate(new RTCIceCandidate(msg.candidate));
      } catch {
        // Ignore stale ICE candidates
      }
    } else if (msg.candidate) {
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
  try {
    const payload = JSON.stringify({ kind: "chat", id, sender: currentUser.email, text });
    const encrypted = await CryptoLayer.encryptText(payload);
    dataChannel.send(encrypted);
    addChatMessage({ id, sender: currentUser.email, text, isMe: true });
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

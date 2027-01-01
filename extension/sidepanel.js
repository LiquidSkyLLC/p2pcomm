import { CryptoLayer } from "./crypto-hook.js";

let ws = null, pc = null, dataChannel = null, localStream = null;
let currentUser = null, activePeerEmail = null;
let isMuted = false, isCamOff = false;

const STUN_CONFIG = { iceServers: [{ urls: "stun:stun.l.google.com:19302" }] };
const $ = (id) => document.getElementById(id);

// Load saved server URL on startup
chrome.storage.local.get(["savedServerUrl"], ({ savedServerUrl }) => {
  if (savedServerUrl) $("serverUrl").value = savedServerUrl;
});

function addMessage(type, text) {
  const div = document.createElement("div");
  div.className = `msg ${type}`;
  div.textContent = text;
  if (type !== "sys") {
    const meta = document.createElement("div");
    meta.className = "msg-meta";
    meta.textContent = new Date().toLocaleTimeString([], { hour: "2-digit", minute: "2-digit" });
    div.appendChild(meta);
  }
  $("chatLog").appendChild(div);
  $("chatLog").scrollTop = $("chatLog").scrollHeight;
}

async function saveContact(email) {
  const { contacts = [] } = await chrome.storage.local.get(["contacts"]);
  const updated = [email, ...contacts.filter(c => c !== email)].slice(0, 6);
  await chrome.storage.local.set({ contacts: updated });
  renderContacts(updated);
}

function renderContacts(contacts) {
  const container = $("recentContacts");
  container.innerHTML = "";
  contacts.forEach(email => {
    const chip = document.createElement("span");
    chip.className = "chip";
    chip.textContent = email;
    chip.onclick = () => { $("peerEmailInput").value = email; };
    container.appendChild(chip);
  });
}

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
          rp: { name: "P2P Comm Extension" },
          user: {
            id: new TextEncoder().encode(savedUser.email),
            name: savedUser.email,
            displayName: savedUser.name || savedUser.email
          },
          pubKeyCredParams: [{ type: "public-key", alg: -7 }],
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

$("logoutBtn").addEventListener("click", () => {
  endCall();
  if (ws) ws.close();
  $("appSection").classList.add("hidden");
  $("authSection").classList.remove("hidden");
  $("chatLog").innerHTML = "";
});

$("permBtn").addEventListener("click", () => {
  chrome.tabs.create({ url: chrome.runtime.getURL("permissions.html") });
});

// --- Signaling ---
async function enterApp() {
  $("authSection").classList.add("hidden");
  $("appSection").classList.remove("hidden");
  $("userEmail").textContent = currentUser.email;

  const { contacts = [] } = await chrome.storage.local.get(["contacts"]);
  renderContacts(contacts);

  ws = new WebSocket($("serverUrl").value.trim());
  ws.onopen = () => {
    $("connDot").classList.add("online");
    ws.send(JSON.stringify({ type: "register", email: currentUser.email }));
    addMessage("sys", "Connected to signaling server.");
  };
  ws.onmessage = async (event) => handleSignal(JSON.parse(event.data));
  ws.onclose = () => {
    $("connDot").classList.remove("online");
    addMessage("sys", "Disconnected from signaling server.");
  };
  ws.onerror = () => addMessage("sys", "Could not reach signaling server.");
}

// --- Media with Graceful Fallback ---
async function getBestLocalMedia() {
  try {
    return await navigator.mediaDevices.getUserMedia({ audio: true, video: true });
  } catch {
    try {
      addMessage("sys", "No camera found — falling back to audio-only.");
      return await navigator.mediaDevices.getUserMedia({ audio: true, video: false });
    } catch {
      addMessage("sys", "No mic or camera found — joining as receive-only.");
      return null;
    }
  }
}

// --- WebRTC ---
function createPeerConnection(peerEmail) {
  if (pc) pc.close();
  activePeerEmail = peerEmail;
  pc = new RTCPeerConnection(STUN_CONFIG);

  pc.onicecandidate = (e) => {
    if (e.candidate) {
      ws.send(JSON.stringify({ type: "ice", to: peerEmail, from: currentUser.email, candidate: e.candidate }));
    }
  };
  pc.ontrack = (e) => {
    $("videoStage").classList.remove("hidden");
    $("remoteVideo").srcObject = e.streams[0];
  };
  pc.ondatachannel = (e) => setupDataChannel(e.channel);
}

function setupDataChannel(dc) {
  dataChannel = dc;
  dataChannel.onopen = () => addMessage("sys", `Connected directly to ${activePeerEmail}`);
  dataChannel.onmessage = async (e) => {
    addMessage("peer", await CryptoLayer.decryptText(e.data));
  };
}

async function startConnection(withAV) {
  const peerEmail = $("peerEmailInput").value.trim();
  if (!peerEmail) {
    addMessage("sys", "Enter a friend's Gmail address first.");
    return;
  }
  await saveContact(peerEmail);
  createPeerConnection(peerEmail);
  setupDataChannel(pc.createDataChannel("chat"));

  if (withAV) {
    $("videoStage").classList.remove("hidden");
    localStream = await getBestLocalMedia();
    if (localStream) {
      $("localVideo").srcObject = localStream;
      localStream.getTracks().forEach(track => pc.addTrack(track, localStream));
    }
  }

  const offer = await pc.createOffer({ offerToReceiveAudio: withAV, offerToReceiveVideo: withAV });
  await pc.setLocalDescription(offer);
  ws.send(JSON.stringify({ type: "offer", to: peerEmail, from: currentUser.email, offer, withAV }));
  addMessage("sys", `Connecting to ${peerEmail}...`);
}

async function handleSignal(msg) {
  if (msg.type === "offer") {
    await saveContact(msg.from);
    $("peerEmailInput").value = msg.from;
    createPeerConnection(msg.from);

    if (msg.withAV) {
      $("videoStage").classList.remove("hidden");
      localStream = await getBestLocalMedia();
      if (localStream) {
        $("localVideo").srcObject = localStream;
        localStream.getTracks().forEach(track => pc.addTrack(track, localStream));
      }
    }
    await pc.setRemoteDescription(new RTCSessionDescription(msg.offer));
    const answer = await pc.createAnswer();
    await pc.setLocalDescription(answer);
    ws.send(JSON.stringify({ type: "answer", to: msg.from, from: currentUser.email, answer }));
  } else if (msg.type === "answer" && pc) {
    await pc.setRemoteDescription(new RTCSessionDescription(msg.answer));
  } else if (msg.type === "ice" && pc) {
    await pc.addIceCandidate(new RTCIceCandidate(msg.candidate));
  }
}

// --- Call Controls ---
function endCall() {
  if (localStream) {
    localStream.getTracks().forEach(t => t.stop());
    localStream = null;
  }
  $("localVideo").srcObject = null;
  $("remoteVideo").srcObject = null;
  $("videoStage").classList.add("hidden");
  isMuted = false;
  isCamOff = false;
  $("muteBtn").textContent = "Mute";
  $("camBtn").textContent = "Cam Off";
}

$("muteBtn").addEventListener("click", () => {
  if (!localStream) return;
  isMuted = !isMuted;
  localStream.getAudioTracks().forEach(t => (t.enabled = !isMuted));
  $("muteBtn").textContent = isMuted ? "Unmute" : "Mute";
});

$("camBtn").addEventListener("click", () => {
  if (!localStream) return;
  isCamOff = !isCamOff;
  localStream.getVideoTracks().forEach(t => (t.enabled = !isCamOff));
  $("camBtn").textContent = isCamOff ? "Cam On" : "Cam Off";
});

$("hangupBtn").addEventListener("click", endCall);
$("connectBtn").addEventListener("click", () => startConnection(false));
$("callBtn").addEventListener("click", () => startConnection(true));

// --- Send Message (Click or Enter) ---
async function sendMessage() {
  const text = $("msgInput").value.trim();
  if (!text || !dataChannel || dataChannel.readyState !== "open") return;
  dataChannel.send(await CryptoLayer.encryptText(text));
  addMessage("me", text);
  $("msgInput").value = "";
}

$("sendBtn").addEventListener("click", sendMessage);
$("msgInput").addEventListener("keydown", (e) => {
  if (e.key === "Enter") sendMessage();
});
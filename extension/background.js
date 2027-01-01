import { DRIVE_VAULT_FOLDER_NAME, DRIVE_SCOPE } from "./config.js";

chrome.sidePanel.setPanelBehavior({ openPanelOnActionClick: true }).catch(() => {});

let standaloneWindowId = null;

// --- Background Service Worker Error Collector ---
const BG_MAX_ERRORS = 50;
let bgErrors = [];

function redactBgText(input) {
  return String(input ?? "")
    .replace(/ya29\.[A-Za-z0-9_\-\.]+/g, "[REDACTED_OAUTH_TOKEN]")
    .replace(/Bearer\s+[A-Za-z0-9_\-\.=]+/gi, "Bearer [REDACTED_TOKEN]")
    .slice(0, 1500);
}

function recordBgError(source, message, details = "") {
  const entry = {
    id: crypto.randomUUID(),
    ts: new Date().toISOString(),
    level: "ERROR",
    source,
    message: redactBgText(message),
    details: redactBgText(details instanceof Error ? `${details.name}: ${details.message}\n${details.stack || ""}` : details)
  };
  bgErrors.push(entry);
  if (bgErrors.length > BG_MAX_ERRORS) bgErrors = bgErrors.slice(-BG_MAX_ERRORS);
  chrome.runtime.sendMessage({ type: "BG_ERROR_LOG", entry }).catch(() => {});
}

self.addEventListener("error", (e) => {
  recordBgError("BG_RUNTIME", e.message || "Service worker error", e.error || `${e.filename}:${e.lineno}`);
});
self.addEventListener("unhandledrejection", (e) => {
  recordBgError("BG_PROMISE", e.reason?.message || String(e.reason || "Unhandled SW rejection"), e.reason);
});


// Track standalone window moves/resizes and persist bounds (encrypted via message or ignored when standalone handles it)
if (chrome.windows && chrome.windows.onBoundsChanged) {
  chrome.windows.onBoundsChanged.addListener((win) => {
    if (win.id === standaloneWindowId && win.state === "normal") {
      // Forward bounds to extension pages for encrypted persistence (avoid storing plaintext in chrome.storage.local)
      chrome.runtime.sendMessage({
        type: "SAVE_STANDALONE_BOUNDS",
        bounds: {
          width: Math.max(340, win.width || 440),
          height: Math.max(480, win.height || 740),
          left: win.left,
          top: win.top
        }
      }).catch(() => {});
    }
  });
}

if (chrome.windows && chrome.windows.onRemoved) {
  chrome.windows.onRemoved.addListener((windowId) => {
    if (windowId === standaloneWindowId) {
      standaloneWindowId = null;
    }
  });
}

function bringStandaloneToFront(winId) {
  const focusOnce = () => {
    chrome.windows.update(winId, { focused: true, drawAttention: true }).catch(() => {});
  };
  focusOnce();
  setTimeout(focusOnce, 180);
  setTimeout(focusOnce, 420);
}

async function openStandaloneWindow(autoLogin, bounds) {
  if (standaloneWindowId !== null) {
    try {
      const existing = await chrome.windows.get(standaloneWindowId);
      if (existing) {
        await chrome.windows.update(standaloneWindowId, {
          focused: true,
          state: existing.state === "minimized" ? "normal" : existing.state
        });
        bringStandaloneToFront(standaloneWindowId);
        return { ok: true, windowId: standaloneWindowId, reused: true };
      }
    } catch {
      standaloneWindowId = null;
    }
  }

  const createOpts = {
    url: chrome.runtime.getURL(`sidepanel.html?mode=window${autoLogin ? "&autoLogin=1" : ""}`),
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
  standaloneWindowId = win.id;
  bringStandaloneToFront(win.id);
  return { ok: true, windowId: win.id, reused: false };
}

// --- Google Drive OAuth2 Token Helper ---
function getDriveToken(interactive = false) {
  return new Promise((resolve, reject) => {
    chrome.identity.getAuthToken({ interactive, scopes: [DRIVE_SCOPE] }, (token) => {
      if (chrome.runtime.lastError || !token) {
        reject(new Error(chrome.runtime.lastError?.message || "Google Drive authorization required."));
        return;
      }
      resolve(token);
    });
  });
}

function removeCachedToken(token) {
  return new Promise((resolve) => {
    chrome.identity.removeCachedAuthToken({ token }, () => resolve());
  });
}

async function driveFetch(url, options = {}, interactive = false, retried = false) {
  const token = await getDriveToken(interactive);
  const headers = { ...(options.headers || {}), Authorization: `Bearer ${token}` };
  const res = await fetch(url, { ...options, headers });
  if (res.status === 401 && !retried) {
    await removeCachedToken(token);
    return driveFetch(url, options, interactive, true);
  }
  return res;
}

async function ensureDriveVaultFolder(interactive = false) {
  const q = encodeURIComponent(
    `name = '${DRIVE_VAULT_FOLDER_NAME.replaceAll("'", "\\'")}' and mimeType = 'application/vnd.google-apps.folder' and trashed = false`
  );
  const listRes = await driveFetch(
    `https://www.googleapis.com/drive/v3/files?q=${q}&fields=files(id,name)&pageSize=10`,
    {},
    interactive
  );
  if (!listRes.ok) {
    const errBody = await listRes.json().catch(() => ({}));
    throw new Error(errBody?.error?.message || `Drive folder query HTTP ${listRes.status}`);
  }
  const listData = await listRes.json();
  if (listData.files && listData.files.length > 0) {
    return listData.files[0].id;
  }

  const createRes = await driveFetch(
    "https://www.googleapis.com/drive/v3/files?fields=id,name",
    {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({
        name: DRIVE_VAULT_FOLDER_NAME,
        mimeType: "application/vnd.google-apps.folder"
      })
    },
    interactive
  );
  if (!createRes.ok) {
    const errBody = await createRes.json().catch(() => ({}));
    throw new Error(errBody?.error?.message || `Drive folder create HTTP ${createRes.status}`);
  }
  const folder = await createRes.json();
  return folder.id;
}

async function driveListVaultFiles(folderId, interactive = false) {
  const q = encodeURIComponent(`'${folderId}' in parents and trashed = false`);
  const allFiles = [];
  let pageToken = null;
  do {
    const pageParam = pageToken ? `&pageToken=${encodeURIComponent(pageToken)}` : "";
    const res = await driveFetch(
      `https://www.googleapis.com/drive/v3/files?q=${q}&fields=nextPageToken,files(id,name,mimeType,size,modifiedTime,createdTime)&orderBy=modifiedTime%20desc&pageSize=100${pageParam}`,
      {},
      interactive
    );
    if (!res.ok) {
      const errBody = await res.json().catch(() => ({}));
      throw new Error(errBody?.error?.message || `Drive list HTTP ${res.status}`);
    }
    const data = await res.json();
    if (Array.isArray(data.files)) allFiles.push(...data.files);
    pageToken = data.nextPageToken || null;
  } while (pageToken);
  return allFiles;
}

async function driveUploadEncryptedFile({ folderId, fileId, name, mimeType, content, interactive }) {
  const boundary = "sc_boundary_" + crypto.randomUUID().replace(/-/g, "");
  const metadata = fileId
    ? { name }
    : { name, parents: [folderId], mimeType: mimeType || "application/octet-stream" };

  const body =
    `--${boundary}\r\n` +
    `Content-Type: application/json; charset=UTF-8\r\n\r\n` +
    `${JSON.stringify(metadata)}\r\n` +
    `--${boundary}\r\n` +
    `Content-Type: ${mimeType || "application/octet-stream"}\r\n\r\n` +
    `${content}\r\n` +
    `--${boundary}--`;

  const url = fileId
    ? `https://www.googleapis.com/upload/drive/v3/files/${encodeURIComponent(fileId)}?uploadType=multipart&fields=id,name,size,modifiedTime`
    : `https://www.googleapis.com/upload/drive/v3/files?uploadType=multipart&fields=id,name,size,modifiedTime`;

  const res = await driveFetch(
    url,
    {
      method: fileId ? "PATCH" : "POST",
      headers: { "Content-Type": `multipart/related; boundary=${boundary}` },
      body
    },
    interactive
  );
  if (!res.ok) {
    const errBody = await res.json().catch(() => ({}));
    throw new Error(errBody?.error?.message || `Drive upload HTTP ${res.status}`);
  }
  return await res.json();
}

async function driveDownloadFile(fileId, interactive = false) {
  const res = await driveFetch(
    `https://www.googleapis.com/drive/v3/files/${encodeURIComponent(fileId)}?alt=media`,
    {},
    interactive
  );
  if (!res.ok) {
    const errBody = await res.json().catch(() => ({}));
    throw new Error(errBody?.error?.message || `Drive download HTTP ${res.status}`);
  }
  return await res.text();
}

async function driveDeleteFile(fileId, interactive = false) {
  const res = await driveFetch(
    `https://www.googleapis.com/drive/v3/files/${encodeURIComponent(fileId)}`,
    { method: "DELETE" },
    interactive
  );
  if (!res.ok && res.status !== 404) {
    const errBody = await res.json().catch(() => ({}));
    throw new Error(errBody?.error?.message || `Drive delete HTTP ${res.status}`);
  }
  return true;
}

chrome.runtime.onMessage.addListener((msg, _sender, sendResponse) => {
  if (msg.type === "OPEN_STANDALONE_WINDOW") {
    openStandaloneWindow(Boolean(msg.autoLogin), msg.bounds || null)
      .then((res) => sendResponse(res))
      .catch((err) => sendResponse({ ok: false, error: err.message }));
    return true;
  }

  if (msg.type === "REGISTER_STANDALONE_WINDOW" && typeof msg.windowId === "number") {
    standaloneWindowId = msg.windowId;
    bringStandaloneToFront(msg.windowId);
    sendResponse({ ok: true });
    return true;
  }

  if (msg.type === "GOOGLE_LOGIN") {
    chrome.identity.getAuthToken({ interactive: true }, async (token) => {
      if (chrome.runtime.lastError || !token) {
        sendResponse({ ok: false, error: chrome.runtime.lastError?.message || "No auth token" });
        return;
      }
      try {
        const res = await fetch("https://www.googleapis.com/oauth2/v3/userinfo", {
          headers: { Authorization: `Bearer ${token}` }
        });
        if (!res.ok) throw new Error(`UserInfo HTTP ${res.status}`);
        const profile = await res.json();
        sendResponse({ ok: true, profile });
      } catch (err) {
        sendResponse({ ok: false, error: err.message });
      }
    });
    return true;
  }

  if (msg.type === "FETCH_GOOGLE_CONTACTS") {
    chrome.identity.getAuthToken(
      {
        interactive: true,
        scopes: ["https://www.googleapis.com/auth/contacts.readonly"]
      },
      async (token) => {
        if (chrome.runtime.lastError || !token) {
          sendResponse({
            ok: false,
            error: chrome.runtime.lastError?.message || "Contacts permission was not granted."
          });
          return;
        }
        try {
          let contacts = [];
          let nextPageToken = null;
          do {
            const url = new URL("https://people.googleapis.com/v1/people/me/connections");
            url.searchParams.set("personFields", "names,emailAddresses");
            url.searchParams.set("pageSize", "1000");
            if (nextPageToken) url.searchParams.set("pageToken", nextPageToken);

            const res = await fetch(url.toString(), {
              headers: { Authorization: `Bearer ${token}` }
            });
            if (!res.ok) {
              const errData = await res.json().catch(() => ({}));
              const errMsg = errData?.error?.message || `People API HTTP ${res.status}`;
              throw new Error(errMsg);
            }
            const data = await res.json();
            const connections = data.connections || [];
            for (const person of connections) {
              const emails = (person.emailAddresses || []).map(e => e.value).filter(Boolean);
              if (emails.length === 0) continue;
              const name = person.names?.[0]?.displayName || "";
              for (const email of emails) {
                contacts.push({ name, email: email.trim().toLowerCase() });
              }
            }
            nextPageToken = data.nextPageToken || null;
          } while (nextPageToken);

          const map = new Map();
          for (const c of contacts) {
            if (!map.has(c.email) || (!map.get(c.email).name && c.name)) {
              map.set(c.email, c);
            }
          }
          const unique = Array.from(map.values()).sort((a, b) =>
            (a.name || a.email).localeCompare(b.name || b.email)
          );
          sendResponse({ ok: true, contacts: unique });
        } catch (err) {
          sendResponse({ ok: false, error: err.message });
        }
      }
    );
    return true;
  }

  // --- Google Drive Encrypted Vault Handlers ---
  if (msg.type === "DRIVE_CHECK_AUTH") {
    getDriveToken(Boolean(msg.interactive))
      .then(() => sendResponse({ ok: true }))
      .catch((err) => sendResponse({ ok: false, error: err.message }));
    return true;
  }

  if (msg.type === "DRIVE_ENSURE_FOLDER") {
    ensureDriveVaultFolder(Boolean(msg.interactive))
      .then((folderId) => sendResponse({ ok: true, folderId }))
      .catch((err) => sendResponse({ ok: false, error: err.message }));
    return true;
  }

  if (msg.type === "DRIVE_LIST_FILES") {
    (async () => {
      const folderId = msg.folderId || (await ensureDriveVaultFolder(Boolean(msg.interactive)));
      const files = await driveListVaultFiles(folderId, Boolean(msg.interactive));
      return { ok: true, folderId, files };
    })()
      .then((res) => sendResponse(res))
      .catch((err) => sendResponse({ ok: false, error: err.message }));
    return true;
  }

  if (msg.type === "DRIVE_UPLOAD_FILE") {
    (async () => {
      const folderId = msg.folderId || (await ensureDriveVaultFolder(Boolean(msg.interactive)));
      const file = await driveUploadEncryptedFile({
        folderId,
        fileId: msg.fileId || null,
        name: msg.name,
        mimeType: msg.mimeType || "application/octet-stream",
        content: msg.content,
        interactive: Boolean(msg.interactive)
      });
      return { ok: true, folderId, file };
    })()
      .then((res) => sendResponse(res))
      .catch((err) => sendResponse({ ok: false, error: err.message }));
    return true;
  }

  if (msg.type === "DRIVE_DOWNLOAD_FILE") {
    driveDownloadFile(msg.fileId, Boolean(msg.interactive))
      .then((content) => sendResponse({ ok: true, content }))
      .catch((err) => sendResponse({ ok: false, error: err.message }));
    return true;
  }

  if (msg.type === "DRIVE_DELETE_FILE") {
    driveDeleteFile(msg.fileId, Boolean(msg.interactive))
      .then(() => sendResponse({ ok: true }))
      .catch((err) => sendResponse({ ok: false, error: err.message }));
    return true;
  }

  if (msg.type === "GET_BG_ERRORS") {
    sendResponse({ ok: true, errors: bgErrors.slice() });
    return true;
  }

  if (msg.type === "CLEAR_BG_ERRORS") {
    bgErrors = [];
    sendResponse({ ok: true });
    return true;
  }

  if (msg.type === "FORCE_RELOAD") {
    chrome.runtime.reload();
  }
});

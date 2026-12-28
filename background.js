chrome.sidePanel.setPanelBehavior({ openPanelOnActionClick: true }).catch(() => {});

let standaloneWindowId = null;

// Track standalone window moves/resizes and persist bounds
if (chrome.windows && chrome.windows.onBoundsChanged) {
  chrome.windows.onBoundsChanged.addListener((win) => {
    if (win.id === standaloneWindowId && win.state === "normal") {
      chrome.storage.local.set({
        standaloneBounds: {
          width: Math.max(340, win.width || 440),
          height: Math.max(480, win.height || 740),
          left: win.left,
          top: win.top
        }
      });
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

async function openStandaloneWindow(autoLogin) {
  // If already open, restore and focus it instead of opening a duplicate
  if (standaloneWindowId !== null) {
    try {
      const existing = await chrome.windows.get(standaloneWindowId);
      if (existing) {
        await chrome.windows.update(standaloneWindowId, {
          focused: true,
          state: existing.state === "minimized" ? "normal" : existing.state
        });
        return { ok: true, windowId: standaloneWindowId, reused: true };
      }
    } catch {
      standaloneWindowId = null;
    }
  }

  const { standaloneBounds } = await chrome.storage.local.get(["standaloneBounds"]);
  const createOpts = {
    url: chrome.runtime.getURL(`sidepanel.html?mode=window${autoLogin ? "&autoLogin=1" : ""}`),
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
    // Fallback without saved coordinates in case monitor layout changed
    delete createOpts.left;
    delete createOpts.top;
    win = await chrome.windows.create(createOpts);
  }
  standaloneWindowId = win.id;
  bringStandaloneToFront(win.id);
  return { ok: true, windowId: win.id, reused: false };
}

chrome.runtime.onMessage.addListener((msg, _sender, sendResponse) => {
  if (msg.type === "OPEN_STANDALONE_WINDOW") {
    openStandaloneWindow(Boolean(msg.autoLogin))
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

          // Deduplicate by email and sort alphabetically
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

  if (msg.type === "FORCE_RELOAD") {
    chrome.runtime.reload();
  }
});

chrome.sidePanel.setPanelBehavior({ openPanelOnActionClick: true }).catch(() => {});

chrome.runtime.onMessage.addListener((msg, _sender, sendResponse) => {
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

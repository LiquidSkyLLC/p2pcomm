// Centralized diagnostic error collector for Secure Comm
// Captures runtime errors, unhandled rejections, console errors/warnings, background SW errors,
// and explicit WebRTC / File Transfer / Signaling / Crypto / Vault failures.
// Sensitive data (OAuth tokens, Bearer headers, JWK private keys, long base64 ciphertexts) is redacted.

import { EXTENSION_VERSION } from "./config.js";

const MAX_ENTRIES = 1000;
const MAX_DETAIL_LEN = 12000;

let entries = [];
let consentState = {
  allowedToSend: false,     // Strictly opt-in; never auto-send without explicit permission
  promptDismissed: false,   // Session/persistent flag for the non-intrusive toast banner
  decidedAt: null
};
let persistAdapter = null;  // { load(key, fallback), save(key, value) } — backed by encrypted Vault storage
let isInitialized = false;
let isCapturing = false;
let onChangeListeners = [];
let onNewErrorListeners = [];
let origConsoleError = null;
let origConsoleWarn = null;

function redactSensitiveText(input) {
  let s = String(input ?? "");
  // Redact OAuth tokens and Authorization headers
  s = s.replace(/ya29\.[A-Za-z0-9_\-\.]+/g, "[REDACTED_OAUTH_TOKEN]");
  s = s.replace(/Bearer\s+[A-Za-z0-9_\-\.=]+/gi, "Bearer [REDACTED_TOKEN]");
  s = s.replace(/(access_token|id_token|refresh_token|client_secret|passphrase|password)([=:"'\s]+)[^\s"',}&]+/gi, "$1$2[REDACTED]");
  // Redact JWK private key fields
  s = s.replace(/"(d|p|q|dp|dq|qi|mlKemPriv|ecdhPrivJwk)"\s*:\s*("[^"]*"|\{[^}]*\})/gi, '"$1":"[REDACTED]"');
  // Redact long base64 / ciphertext blobs (80+ chars with no spaces)
  s = s.replace(/[A-Za-z0-9+/=]{80,}/g, "[REDACTED_BLOB]");
  if (s.length > MAX_DETAIL_LEN) {
    s = s.slice(0, MAX_DETAIL_LEN) + "... [truncated]";
  }
  return s;
}

function serializeDetails(details) {
  if (details === undefined || details === null) return "";
  if (details instanceof Error) {
    const parts = [`${details.name || "Error"}: ${details.message || ""}`];
    if (details.stack) parts.push(details.stack);
    return redactSensitiveText(parts.join("\n"));
  }
  if (typeof details === "string") return redactSensitiveText(details);
  try {
    return redactSensitiveText(JSON.stringify(details, (_k, v) => {
      if (v instanceof Error) {
        return { name: v.name, message: v.message, stack: v.stack };
      }
      return v;
    }, 2));
  } catch {
    return redactSensitiveText(String(details));
  }
}

function emitChange() {
  for (const fn of onChangeListeners) {
    try { fn(entries); } catch {}
  }
}

function emitNewError(entry) {
  if (entry.level !== "ERROR") return;
  for (const fn of onNewErrorListeners) {
    try { fn(entry, consentState); } catch {}
  }
}

function scheduleSaveEntries() {
  if (!persistAdapter) return;
  persistAdapter.save("errorLog", entries).catch(() => {});
}

function pushEntry({ level = "ERROR", source = "APP", message = "", details = "", ts = null, id = null }) {
  if (isCapturing) return null;
  isCapturing = true;
  try {
    const cleanMsg = redactSensitiveText(message || "Unknown error");
    const cleanDetails = serializeDetails(details);
    const entry = {
      id: id || (crypto?.randomUUID ? crypto.randomUUID() : String(Date.now()) + Math.random().toString(16).slice(2)),
      ts: ts || new Date().toISOString(),
      version: EXTENSION_VERSION,
      level: level === "WARN" ? "WARN" : "ERROR",
      source: String(source || "APP").toUpperCase().slice(0, 20),
      message: cleanMsg,
      details: cleanDetails
    };
    entries.push(entry);
    if (entries.length > MAX_ENTRIES) {
      entries = entries.slice(entries.length - MAX_ENTRIES);
    }
    scheduleSaveEntries();
    emitChange();
    if (verboseEnabled) { verboseEntries.push({ ts: entry.ts, level: entry.level, source: entry.source, action: entry.message, detail: entry.details }); if (verboseEntries.length > MAX_VERBOSE_ENTRIES) verboseEntries = verboseEntries.slice(-MAX_VERBOSE_ENTRIES); emitVerboseChange(); }
    if (entry.level === "ERROR") {
      emitNewError(entry);
    }
    return entry;
  } finally {
    isCapturing = false;
  }
}

function init() {
  if (isInitialized) return;
  isInitialized = true;

  // Capture synchronous / script errors
  window.addEventListener("error", (event) => {
    const loc = event.filename ? ` (${event.filename}:${event.lineno || 0}:${event.colno || 0})` : "";
    const detail = event.error ? event.error : `${event.message || "Script error"}${loc}`;
    pushEntry({
      level: "ERROR",
      source: "RUNTIME",
      message: `${event.message || "Uncaught error"}${loc}`,
      details: detail
    });
  });

  // Capture unhandled Promise rejections
  window.addEventListener("unhandledrejection", (event) => {
    const reason = event.reason;
    const msg = reason instanceof Error
      ? `${reason.name}: ${reason.message}`
      : String(reason || "Unhandled promise rejection");
    pushEntry({
      level: "ERROR",
      source: "PROMISE",
      message: msg,
      details: reason
    });
  });

  // Mirror console.error & console.warn without breaking DevTools output
  origConsoleError = console.error.bind(console);
  origConsoleWarn = console.warn.bind(console);

  console.error = (...args) => {
    try {
      origConsoleError(...args);
    } catch {}
    if (!isCapturing) {
      const text = args.map(a => (a instanceof Error ? `${a.name}: ${a.message}` : String(a))).join(" ");
      const errObj = args.find(a => a instanceof Error);
      pushEntry({ level: "ERROR", source: "CONSOLE", message: text, details: errObj || "" });
    }
  };

  console.warn = (...args) => {
    try {
      origConsoleWarn(...args);
    } catch {}
    if (!isCapturing) {
      const text = args.map(a => (a instanceof Error ? `${a.name}: ${a.message}` : String(a))).join(" ");
      const errObj = args.find(a => a instanceof Error);
      pushEntry({ level: "WARN", source: "CONSOLE", message: text, details: errObj || "" });
    }
  };
}

async function attachPersistence(adapter) {
  persistAdapter = adapter;
  try {
    const savedLogs = await adapter.load("errorLog", []);
    if (Array.isArray(savedLogs) && savedLogs.length > 0) {
      // Merge saved logs before any logs captured during startup, deduplicated by id
      const seen = new Set(entries.map(e => e.id));
      const merged = [];
      for (const s of savedLogs) {
        if (!s || !s.id || seen.has(s.id)) continue;
        // Auto-prune legacy benign SCTP Cause Code 12 ("User-Initiated Abort") entries from pre-v2.7.11 builds
        const det = String(s.details || "");
        if (!s.version && s.source === "WEBRTC" && (det.includes('"sctpCauseCode": 12') || det.includes("User-Initiated Abort"))) {
          continue;
        }
        if (s.version && ["2.7.49", "2.7.50"].includes(s.version) && s.source === "WEBRTC" && s.message.includes("1798576240341ms")) {
          continue;
        }
        seen.add(s.id);
        merged.push(s);
      }
      merged.push(...entries);
      merged.sort((a, b) => String(a.ts || "").localeCompare(String(b.ts || "")));
      entries = merged.slice(-MAX_ENTRIES);
      scheduleSaveEntries();
    }
    const savedConsent = await adapter.load("errorConsent", null);
    if (savedConsent && typeof savedConsent === "object") {
      consentState = {
        allowedToSend: Boolean(savedConsent.allowedToSend),
        promptDismissed: Boolean(savedConsent.promptDismissed),
        decidedAt: savedConsent.decidedAt || null
      };
    }
    emitChange();
  } catch {}
}

function capture(source, message, details = "") {
  const errMsg = details instanceof Error && !message ? `${details.name}: ${details.message}` : message;
  return pushEntry({ level: "ERROR", source, message: errMsg, details });
}

function warn(source, message, details = "") {
  return pushEntry({ level: "WARN", source, message, details });
}

function ingestRemote(remoteEntry) {
  if (!remoteEntry || typeof remoteEntry !== "object") return null;
  if (remoteEntry.id && entries.some(e => e.id === remoteEntry.id)) return null;
  return pushEntry({
    id: remoteEntry.id,
    ts: remoteEntry.ts,
    level: remoteEntry.level || "ERROR",
    source: remoteEntry.source || "BG",
    message: remoteEntry.message || "Background error",
    details: remoteEntry.details || ""
  });
}

function getEntries() {
  return entries.slice();
}

function getCount() {
  return entries.length;
}

function getErrorCount() {
  return entries.filter(e => e.level === "ERROR").length;
}

function clear() {
  entries = [];
  scheduleSaveEntries();
  emitChange();
}

function getConsent() {
  return { ...consentState };
}

async function setConsent({ allowedToSend, promptDismissed }) {
  if (typeof allowedToSend === "boolean") consentState.allowedToSend = allowedToSend;
  if (typeof promptDismissed === "boolean") consentState.promptDismissed = promptDismissed;
  consentState.decidedAt = new Date().toISOString();
  if (persistAdapter) {
    await persistAdapter.save("errorConsent", consentState).catch(() => {});
  }
  emitChange();
  return getConsent();
}

function onChange(fn) {
  if (typeof fn === "function") onChangeListeners.push(fn);
}

function onNewError(fn) {
  if (typeof fn === "function") onNewErrorListeners.push(fn);
}

function formatReport(context = {}) {
  const lines = [
    `Secure Comm Diagnostic Error Report`,
    `Version: v${EXTENSION_VERSION}`,
    `Generated: ${new Date().toISOString()}`,
    `Platform: ${navigator.platform || "unknown"}`,
    `User Agent: ${navigator.userAgent || "unknown"}`,
    `Mode: ${context.mode || "unknown"}`,
    `Signaling State: ${context.wsState || "unknown"}`,
    `WebRTC State: pc=${context.pcState || "none"}, ice=${context.iceState || "none"}, sig=${context.sigState || "none"}, maxMsg=${context.sctpMaxMsg || "unknown"}`,
    `DataChannel State: dc=${context.dcState || "none"}, buffered=${context.dcBuffered ?? "n/a"}`,
    `Crypto Suite: ${context.cryptoSuite || "None"}`,
    `Note: Chat messages, file contents, encryption keys, and OAuth tokens are excluded/redacted.`,
    `Total Logged Entries: ${entries.length}`,
    ``,
    `--- ERROR LOG ---`
  ];

  if (entries.length === 0) {
    lines.push("(No errors or warnings recorded.)");
  } else {
    entries.forEach((e, idx) => {
      const verTag = e.version ? `v${e.version}` : "legacy";
      lines.push(`[${idx + 1}] ${e.ts} | ${verTag} | ${e.level} | ${e.source} | ${e.message}`);
      if (e.details) {
        const indented = String(e.details).split("\n").map(l => `    ${l}`).join("\n");
        lines.push(indented);
      }
    });
  }
  return lines.join("\n");
}


// --- Verbose Plaintext Action Debug Mode (opt-in, never auto-sent) ---
const MAX_VERBOSE_ENTRIES = 20000;
let verboseEnabled = true;
let verboseEntries = [];
let verboseListeners = [];

function emitVerboseChange() {
  for (const fn of verboseListeners) {
    try { fn({ enabled: verboseEnabled, count: verboseEntries.length }); } catch {}
  }
}

function setVerboseEnabled(enabled) {
  verboseEnabled = Boolean(enabled);
  const ts = new Date().toISOString();
  verboseEntries.push({
    ts,
    level: "INFO",
    source: "VERBOSE",
    action: verboseEnabled ? "verbose_enabled" : "verbose_disabled",
    detail: `Verbose plaintext logging ${verboseEnabled ? "ENABLED" : "DISABLED"}`
  });
  if (verboseEntries.length > MAX_VERBOSE_ENTRIES) {
    verboseEntries = verboseEntries.slice(-MAX_VERBOSE_ENTRIES);
  }
  emitVerboseChange();
}

function isVerboseEnabled() {
  return verboseEnabled;
}

function logAction(source, action, details = "") {
  if (!verboseEnabled) return;
  const ts = new Date().toISOString();
  const cleanAction = redactSensitiveText(action || "action");
  const cleanDetail = serializeDetails(details);
  verboseEntries.push({
    ts,
    level: "INFO",
    source: String(source || "ACTION").toUpperCase().slice(0, 20),
    action: cleanAction,
    detail: cleanDetail
  });
  if (verboseEntries.length > MAX_VERBOSE_ENTRIES) {
    verboseEntries = verboseEntries.slice(-MAX_VERBOSE_ENTRIES);
  }
  emitVerboseChange();
}

function getVerboseEntries() {
  return verboseEntries.slice();
}

function clearVerbose() {
  verboseEntries = [];
  emitVerboseChange();
}

function onVerboseChange(fn) {
  if (typeof fn === "function") verboseListeners.push(fn);
}

function formatVerboseReport(context = {}) {
  const lines = [
    "Secure Comm Verbose Plaintext Action Log",
    `Version: v${EXTENSION_VERSION}`,
    `Generated: ${new Date().toISOString()}`,
    `Platform: ${navigator.platform || "unknown"}`,
    `Mode: ${context.mode || "unknown"}`,
    `Device ID: ${context.deviceId || "unknown"}`,
    `Device Label: ${context.deviceLabel || "unknown"}`,
    `Signaling State: ${context.wsState || "unknown"}`,
    `WebRTC State: pc=${context.pcState || "none"}, ice=${context.iceState || "none"}, sig=${context.sigState || "none"}`,
    `DataChannel State: dc=${context.dcState || "none"}, buffered=${context.dcBuffered ?? "n/a"}`,
    `Crypto Suite: ${context.cryptoSuite || "None"}`,
    "Note: Sensitive tokens/keys are redacted; plaintext actions are only kept while Verbose Mode is enabled.",
    `Total Action Entries: ${verboseEntries.length}`,
    "",
    "--- ACTION LOG ---"
  ];
  if (verboseEntries.length === 0) {
    lines.push("(No verbose action entries recorded.)");
  } else {
    verboseEntries.forEach((e, idx) => {
      lines.push(`[${idx + 1}] ${e.ts} | ${e.level} | ${e.source} | ${e.action}`);
      if (e.detail) {
        const indented = String(e.detail).split("\n").map(l => `    ${l}`).join("\n");
        lines.push(indented);
      }
    });
  }
  return lines.join("\n");
}

export const ErrorLogger = {
  init,
  attachPersistence,
  capture,
  warn,
  ingestRemote,
  getEntries,
  getCount,
  getErrorCount,
  clear,
  getConsent,
  setConsent,
  onChange,
  onNewError,
  formatReport,
  redactSensitiveText,
  setVerboseEnabled,
  isVerboseEnabled,
  logAction,
  getVerboseEntries,
  clearVerbose,
  onVerboseChange,
  formatVerboseReport
};

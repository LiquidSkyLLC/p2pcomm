// Pre-configured settings for Secure Comm v2.7.38
export const DEFAULT_SIGNALING_URL = "wss://secure-comm-signaling-674340361768.us-west1.run.app";
export const EXTENSION_VERSION = "2.7.107";

// GitHub repository used for "Share Extension", "Updates", and optional Error Reports (supports Pre-releases)
export const GITHUB_REPO_OWNER = "LiquidSkyLLC";
export const GITHUB_REPO_NAME = "p2pcomm";
export const GITHUB_DOWNLOAD_URL = `https://github.com/${GITHUB_REPO_OWNER}/${GITHUB_REPO_NAME}/releases`;
export const GITHUB_RELEASES_API = `https://api.github.com/repos/${GITHUB_REPO_OWNER}/${GITHUB_REPO_NAME}/releases`;
export const GITHUB_ISSUES_NEW_URL = `https://github.com/${GITHUB_REPO_OWNER}/${GITHUB_REPO_NAME}/issues/new`;

// Optional direct developer error reporting targets (only used after explicit user consent)
export const DEVELOPER_REPORT_EMAIL = "";     // Optional: set a support email for mailto: reporting
export const DEVELOPER_REPORT_ENDPOINT = "";  // Optional: set an HTTPS POST endpoint for direct submission

// Google Drive Vault folder (all files inside are client-side encrypted .scenc envelopes)
export const DRIVE_VAULT_FOLDER_NAME = "Secure Comm Vault";
export const DRIVE_VAULT_KEY_FILENAME = "secure-comm-vault-key.json";
export const DRIVE_SCOPE = "https://www.googleapis.com/auth/drive.file";

// Optional HTTPS endpoint for sending 6-digit Email 2FA verification codes to non-Gmail users
// Expected: POST { action: "send", email } -> { ok: true } and POST { action: "verify", email, code } -> { ok: true }
export const AUTH_OTP_ENDPOINT = "";

// Pre-configured settings for Secure Comm v2.7.7
export const DEFAULT_SIGNALING_URL = "wss://secure-comm-signaling-674340361768.us-west1.run.app";
export const EXTENSION_VERSION = "2.7.7";

// GitHub repository used for "Share Extension" and "Updates" (supports Pre-releases)
export const GITHUB_REPO_OWNER = "LiquidSkyLLC";
export const GITHUB_REPO_NAME = "p2pcomm";
export const GITHUB_DOWNLOAD_URL = `https://github.com/${GITHUB_REPO_OWNER}/${GITHUB_REPO_NAME}/releases`;
export const GITHUB_RELEASES_API = `https://api.github.com/repos/${GITHUB_REPO_OWNER}/${GITHUB_REPO_NAME}/releases`;

// Google Drive Vault folder (all files inside are client-side encrypted .scenc envelopes)
export const DRIVE_VAULT_FOLDER_NAME = "Secure Comm Vault";
export const DRIVE_VAULT_KEY_FILENAME = "secure-comm-vault-key.json";
export const DRIVE_SCOPE = "https://www.googleapis.com/auth/drive.file";

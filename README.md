# P2P Comm Extension (Phase 1 Prototype)

Manifest V3 Chrome Extension for global P2P messaging and audio/video calls via WebRTC, with Google OAuth + WebAuthn biometrics and a stubbed crypto layer ready for Post-Quantum Encryption (Phase 2).

## Quick Start (LAN Testing)
1. Start the signaling server on Machine A:
   ```bash
   cd server && npm install && node signaling.js
   ```
2. Add your Google OAuth Client ID to `extension/manifest.json`.
3. Load `extension/` in Chrome via `chrome://extensions` (Developer Mode -> Load unpacked) on both machines.
4. Enter `ws://<MACHINE_A_LAN_IP>:8080`, sign in with Google, grant Mic/Cam permissions, and exchange invite codes.

# P2P Comm v2 (Self-Configuring & Post-Quantum Encrypted)

## One-Time Setup (On Your Main Mac)
1. Deploy the public signaling server to Google Cloud Run:
   ```bash
   cd server
   gcloud run deploy p2p-signaling --source . --region us-west1 --allow-unauthenticated --session-affinity
   ```
   Copy the returned `https://...run.app` URL and change `https://` to `wss://`.

2. Copy your existing `key.pem` into this folder (so every PC gets the exact same Extension ID).

3. Run the one-command release builder:
   ```bash
   ./build-release.sh wss://your-cloud-run-url.run.app
   ```
   This bundles ML-KEM-768 (`@noble/post-quantum`), locks your permanent Extension ID, bakes in your public Cloud Run URL, and generates **`p2p-comm-extension.zip`**.

## Deploying on Any PC (Zero Configuration)
1. Unzip `p2p-comm-extension.zip`.
2. Open `chrome://extensions`, enable **Developer mode**, click **Load unpacked**, and select the unzipped folder.
3. Click the extension icon and click **Sign in with Google**—no server URLs or manual edits required.

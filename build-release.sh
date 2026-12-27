#!/bin/bash
set -e

SERVER_URL="$1"
if [ -n "$SERVER_URL" ]; then
  echo "export const DEFAULT_SIGNALING_URL = \"$SERVER_URL\";" > extension/config.js
  echo "Baked public signaling URL: $SERVER_URL"
fi

echo "1. Bundling @noble/post-quantum (ML-KEM-768)..."
npm install --no-save @noble/post-quantum esbuild >/dev/null 2>&1
npx esbuild node_modules/@noble/post-quantum/ml-kem.js \
  --bundle --format=esm --minify \
  --outfile=extension/lib/ml-kem.bundle.js

if [ -f key.pem ]; then
  echo "2. Injecting permanent public key from key.pem into extension/manifest.json..."
  PUBKEY=$(openssl rsa -in key.pem -pubout -outform DER 2>/dev/null | openssl base64 -A)
  python3 -c 'import json, sys; p="extension/manifest.json"; d=json.load(open(p)); d["key"]=sys.argv[1]; json.dump(d, open(p,"w"), indent=2)' "$PUBKEY"
else
  echo "2. Note: key.pem not found in this folder. Copy your existing key.pem here to lock the Extension ID."
fi

echo "3. Creating distributable p2p-comm-extension.zip..."
rm -f p2p-comm-extension.zip
(cd extension && zip -r ../p2p-comm-extension.zip . >/dev/null)
echo "Done! Send p2p-comm-extension.zip to any PC — it will self-configure on load."

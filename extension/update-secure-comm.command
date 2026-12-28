#!/bin/bash
set -e
cd "$(dirname "$0")"

echo "Checking GitHub for the latest Secure Comm release..."
API_URL="https://api.github.com/repos/LiquidSkyLLC/p2pcomm/releases"

DOWNLOAD_INFO=$(curl -fsSL -H "Accept: application/vnd.github+json" "$API_URL" | python3 -c '
import json, sys
releases = json.load(sys.stdin)
rel = next((r for r in releases if not r.get("draft")), None)
if not rel:
    sys.exit("No published releases found.")
asset = next((a for a in rel.get("assets", []) if a["name"].endswith(".zip")), None)
if not asset:
    sys.exit("No .zip asset found in release " + rel.get("tag_name", ""))
print(rel["tag_name"])
print(asset["browser_download_url"])
')

TAG=$(echo "$DOWNLOAD_INFO" | sed -n '1p')
ZIP_URL=$(echo "$DOWNLOAD_INFO" | sed -n '2p')

echo "Downloading Secure Comm $TAG..."
TMP_ZIP="/tmp/secure-comm-update.zip"
curl -fsSL -L -o "$TMP_ZIP" "$ZIP_URL"

echo "Extracting update (keeping lib/ folder intact)..."
unzip -o -q "$TMP_ZIP" -d .
rm -f "$TMP_ZIP"

echo ""
echo "Updated to $TAG! Click the Reload button inside Secure Comm (or chrome://extensions)."
read -n 1 -s -r -p "Press any key to close..."
echo ""
// Internal Secure Comm Archive (.scpak) — pure JS ZIP/STORE/DEFLATE-compatible container + HMAC-SHA256 signing
// Avoids legacy OS/Chrome MIME/UTI crashes (e.g. .dmg on macOS 10.15) during P2P transfer.

const encUtf8 = new TextEncoder();
const decUtf8 = new TextDecoder();

const MAGIC = new Uint8Array([0x53, 0x43, 0x50, 0x4B]); // "SCPK"
const VERSION = 1;
const MAX_COMPACT_ARCHIVE_BYTES = 150 * 1024 * 1024; // 150 MB guard for in-memory pack/sign/unpack

function concatBytes(parts) {
  let total = 0;
  for (const p of parts) total += p.length;
  const out = new Uint8Array(total);
  let off = 0;
  for (const p of parts) {
    out.set(p, off);
    off += p.length;
  }
  return out;
}

function toHex(buf) {
  return Array.from(new Uint8Array(buf))
    .map(b => b.toString(16).padStart(2, "0"))
    .join("");
}

async function deflateBytes(plainBytes) {
  if (typeof CompressionStream === "function") {
    const cs = new CompressionStream("deflate-raw");
    const writer = cs.writable.getWriter();
    writer.write(plainBytes);
    writer.close();
    const buf = await new Response(cs.readable).arrayBuffer();
    return { method: "deflate-raw", data: new Uint8Array(buf) };
  }
  return { method: "store", data: plainBytes };
}

async function inflateBytes(compBytes, method) {
  if (method === "deflate-raw" && typeof DecompressionStream === "function") {
    const ds = new DecompressionStream("deflate-raw");
    const writer = ds.writable.getWriter();
    writer.write(compBytes);
    writer.close();
    const buf = await new Response(ds.readable).arrayBuffer();
    return new Uint8Array(buf);
  }
  return compBytes;
}

// Derive a deterministic session-bound HMAC signing key from the shared secret or AES session key
async function importSigningKey(rawSecretBytes) {
  const keyMaterial = rawSecretBytes && rawSecretBytes.length > 0
    ? rawSecretBytes
    : encUtf8.encode("SC-ARCHIVE-DEFAULT-KEY");
  const digest = await crypto.subtle.digest("SHA-256", keyMaterial);
  return crypto.subtle.importKey(
    "raw",
    digest,
    { name: "HMAC", hash: "SHA-256" },
    false,
    ["sign", "verify"]
  );
}

// Pack one or more File objects into a signed .scpak container
export async function packAndSignFiles(fileEntries, signingSecretBytes = null) {
  let totalRaw = 0;
  for (const fe of fileEntries) totalRaw += fe.size || 0;
  if (totalRaw > MAX_COMPACT_ARCHIVE_BYTES) {
    return { packed: false, reason: "exceeds-in-memory-limit" };
  }

  const entries = [];
  const manifestFiles = [];
  let compressedTotal = 0;

  for (const fe of fileEntries) {
    const raw = new Uint8Array(await fe.file.arrayBuffer());
    const sha256 = toHex(await crypto.subtle.digest("SHA-256", raw));
    const { method, data } = await deflateBytes(raw);
    const nameBytes = encUtf8.encode(fe.name);
    const typeBytes = encUtf8.encode(fe.type || "application/octet-stream");
    const methodByte = method === "deflate-raw" ? 1 : 0;

    // Entry binary: [nameLen:u16][typeLen:u16][method:u8][origLen:u32][compLen:u32][name][type][compData]
    const hdr = new Uint8Array(13);
    const dv = new DataView(hdr.buffer);
    dv.setUint16(0, nameBytes.length, false);
    dv.setUint16(2, typeBytes.length, false);
    hdr[4] = methodByte;
    dv.setUint32(5, raw.length, false);
    dv.setUint32(9, data.length, false);

    const packedEntry = concatBytes([hdr, nameBytes, typeBytes, data]);
    entries.push(packedEntry);
    compressedTotal += data.length;
    manifestFiles.push({
      fileId: fe.fileId,
      name: fe.name,
      type: fe.type || "application/octet-stream",
      size: raw.length,
      compressedSize: data.length,
      method,
      sha256
    });
  }

  const payloadBlob = concatBytes(entries);
  const manifestBytes = encUtf8.encode(JSON.stringify({
    format: "secure-comm-archive",
    v: VERSION,
    files: manifestFiles
  }));

  const signKey = await importSigningKey(signingSecretBytes);
  const toSign = concatBytes([MAGIC, new Uint8Array([VERSION]), manifestBytes, payloadBlob]);
  const sig = new Uint8Array(await crypto.subtle.sign("HMAC", signKey, toSign));

  const mLen = new Uint8Array(4);
  new DataView(mLen.buffer).setUint32(0, manifestBytes.length, false);
  const sLen = new Uint8Array(2);
  new DataView(sLen.buffer).setUint16(0, sig.length, false);

  const archiveBytes = concatBytes([
    MAGIC,
    new Uint8Array([VERSION]),
    mLen,
    manifestBytes,
    sLen,
    sig,
    payloadBlob
  ]);

  return {
    packed: true,
    archiveBytes,
    manifestFiles,
    rawTotal: totalRaw,
    compressedTotal
  };
}

// Verify HMAC signature, SHA-256 digests, and unpack .scpak back into original files
export async function verifyAndUnpackArchive(archiveBytes, signingSecretBytes = null) {
  const data = archiveBytes instanceof Uint8Array ? archiveBytes : new Uint8Array(archiveBytes);
  if (data.length < 13) throw new Error("Archive too short.");
  for (let i = 0; i < 4; i++) {
    if (data[i] !== MAGIC[i]) throw new Error("Invalid archive magic header.");
  }
  const ver = data[4];
  if (ver !== VERSION) throw new Error(`Unsupported archive version: ${ver}`);

  const dv = new DataView(data.buffer, data.byteOffset, data.byteLength);
  let off = 5;
  const manifestLen = dv.getUint32(off, false);
  off += 4;
  if (off + manifestLen + 2 > data.length) throw new Error("Truncated archive manifest.");
  const manifestBytes = data.slice(off, off + manifestLen);
  off += manifestLen;

  const sigLen = dv.getUint16(off, false);
  off += 2;
  if (off + sigLen > data.length) throw new Error("Truncated archive signature.");
  const sigBytes = data.slice(off, off + sigLen);
  off += sigLen;

  const payloadBlob = data.slice(off);
  const signKey = await importSigningKey(signingSecretBytes);
  const toVerify = concatBytes([MAGIC, new Uint8Array([ver]), manifestBytes, payloadBlob]);
  const signatureValid = await crypto.subtle.verify("HMAC", signKey, sigBytes, toVerify);
  if (!signatureValid) {
    throw new Error("Archive HMAC-SHA256 signature verification failed (tampered or mismatched key).");
  }

  const manifest = JSON.parse(decUtf8.decode(manifestBytes));
  const filesOut = [];
  let pOff = 0;
  const pDv = new DataView(payloadBlob.buffer, payloadBlob.byteOffset, payloadBlob.byteLength);

  for (const meta of (manifest.files || [])) {
    if (pOff + 13 > payloadBlob.length) throw new Error("Truncated archive entry header.");
    const nameLen = pDv.getUint16(pOff, false);
    const typeLen = pDv.getUint16(pOff + 2, false);
    const methodByte = payloadBlob[pOff + 4];
    const origLen = pDv.getUint32(pOff + 5, false);
    const compLen = pDv.getUint32(pOff + 9, false);
    pOff += 13;

    const name = decUtf8.decode(payloadBlob.slice(pOff, pOff + nameLen));
    pOff += nameLen;
    const mime = decUtf8.decode(payloadBlob.slice(pOff, pOff + typeLen));
    pOff += typeLen;
    const compData = payloadBlob.slice(pOff, pOff + compLen);
    pOff += compLen;

    const method = methodByte === 1 ? "deflate-raw" : "store";
    const rawBytes = await inflateBytes(compData, method);
    if (rawBytes.length !== origLen) {
      throw new Error(`Size mismatch after unpack for ${name} (${rawBytes.length} != ${origLen}).`);
    }
    if (meta.sha256) {
      const actualSha = toHex(await crypto.subtle.digest("SHA-256", rawBytes));
      if (actualSha !== meta.sha256) {
        throw new Error(`SHA-256 checksum mismatch for ${name}.`);
      }
    }
    filesOut.push({
      fileId: meta.fileId,
      name,
      type: mime || meta.type || "application/octet-stream",
      size: rawBytes.length,
      sha256: meta.sha256,
      bytes: rawBytes,
      signatureVerified: true
    });
  }

  return { verified: true, files: filesOut };
}

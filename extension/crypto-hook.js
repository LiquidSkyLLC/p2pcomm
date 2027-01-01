export const CryptoLayer = {
  enabled: false,
  async encryptText(plaintext) { return plaintext; },
  async decryptText(payload) { return payload; }
};

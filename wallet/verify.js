function verify_words(n, words) {
  if (n <= 96 || n > 1264 || n > 4 * words.length) return io_fail(22);
  const crypto = require('node:crypto');
  const bytes = Buffer.from(Uint8Array.from({length: n}, (_, j) => words[j >> 2] >>> (8 * (j % 4))));
  const key = Buffer.concat([Buffer.from('302a300506032b6570032100', 'hex'), bytes.subarray(0, 32)]);
  return crypto.verify(null, bytes.subarray(96), {key, type: 'spki', format: 'der'}, bytes.subarray(32, 96))
    ? io_done(1) : io_fail(22);
}
io_eff(CID(verify.words), verify_words);

function recover_words(n, words) {
  if (n !== 97 || words.length < 25) return io_fail(22);
  const input = Uint8Array.from({length: n}, (_, j) => words[j >> 2] >>> (8 * (j % 4)));
  if (input[96] > 1) return io_fail(22);
  const ffi = require('bun:ffi'), p = 'ptr', i = 'i32';
  const paths = process.env.BEND_LIBSECP256K1 ? [process.env.BEND_LIBSECP256K1] : [
    '/opt/homebrew/opt/secp256k1/lib/libsecp256k1.dylib', '/usr/local/opt/secp256k1/lib/libsecp256k1.dylib',
    'libsecp256k1.dylib', 'libsecp256k1.so'];
  for (const path of paths) {
    let lib;
    try {
      lib = ffi.dlopen(path, {
        secp256k1_context_create: {args: ['u32'], returns: p},
        secp256k1_context_destroy: {args: [p], returns: 'void'},
        secp256k1_ecdsa_recoverable_signature_parse_compact: {args: [p,p,p,i], returns: i},
        secp256k1_ecdsa_recover: {args: [p,p,p,p], returns: i},
        secp256k1_ec_pubkey_serialize: {args: [p,p,p,p,'u32'], returns: i},
      });
    } catch { continue; }
    const s = lib.symbols, ctx = s.secp256k1_context_create(1);
    try {
      const sig = new Uint8Array(65), pub = new Uint8Array(64), out = new Uint8Array(65);
      const len = new BigUint64Array([65n]);
      if (!ctx || !s.secp256k1_ecdsa_recoverable_signature_parse_compact(ctx, sig, input.subarray(32), input[96]) ||
          !s.secp256k1_ecdsa_recover(ctx, pub, sig, input) || !s.secp256k1_ec_pubkey_serialize(ctx, out, len, pub, 2) || len[0] !== 65n) return io_fail(22);
      const view = new DataView(out.buffer);
      return io_done(io_tup(64, Array.from({length: 16}, (_, j) => view.getUint32(1 + 4*j, true))));
    } finally {
      if (ctx) s.secp256k1_context_destroy(ctx);
      lib.close();
    }
  }
  return io_fail(1);
}

io_eff(CID(recover.words), recover_words);

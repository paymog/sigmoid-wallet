function wallet_secp(op, key, msg) {
  const ffi = require('bun:ffi');
  const p = 'ptr', i = 'i32';
  const symbols = {
    secp256k1_context_create: {args: ['u32'], returns: p},
    secp256k1_context_destroy: {args: [p], returns: 'void'},
    secp256k1_context_randomize: {args: [p,p], returns: i},
    secp256k1_ec_pubkey_create: {args: [p,p,p], returns: i},
    secp256k1_ec_pubkey_serialize: {args: [p,p,p,p,'u32'], returns: i},
    secp256k1_ecdsa_sign_recoverable: {args: [p,p,p,p,p,p], returns: i},
    secp256k1_ecdsa_recoverable_signature_serialize_compact: {args: [p,p,p,p], returns: i},
  };
  const paths = process.env.BEND_LIBSECP256K1 ? [process.env.BEND_LIBSECP256K1] : [
    '/opt/homebrew/opt/secp256k1/lib/libsecp256k1.dylib', '/usr/local/opt/secp256k1/lib/libsecp256k1.dylib',
    'libsecp256k1.dylib', 'libsecp256k1.so'];
  for (const path of paths) {
    let lib;
    try { lib = ffi.dlopen(path, symbols); } catch { continue; }
    const s = lib.symbols, ctx = s.secp256k1_context_create(1);
    const seed = new Uint8Array(32);
    try {
      crypto.getRandomValues(seed);
      if (!ctx || !s.secp256k1_context_randomize(ctx, seed)) return null;
      const out = new Uint8Array(65), tmp = new Uint8Array(65);
      if (op === 0) {
        const len = new BigUint64Array([65n]);
        if (!s.secp256k1_ec_pubkey_create(ctx, tmp, key) || !s.secp256k1_ec_pubkey_serialize(ctx, out, len, tmp, 2)) return null;
      } else {
        const id = new Uint32Array(1);
        if (!s.secp256k1_ecdsa_sign_recoverable(ctx, tmp, msg, key, null, null) ||
            !s.secp256k1_ecdsa_recoverable_signature_serialize_compact(ctx, out, id, tmp) || id[0] > 1) return null;
        out[64] = id[0];
      }
      return out;
    } finally {
      seed.fill(0);
      if (ctx) s.secp256k1_context_destroy(ctx);
      lib.close();
    }
  }
  return null;
}

function wallet_ed(op, key, msg) {
  const c = require('node:crypto');
  const der = Buffer.concat([Buffer.from('302e020100300506032b657004220420', 'hex'), key]);
  try {
    const sk = c.createPrivateKey({key: der, format: 'der', type: 'pkcs8'});
    if (op === 2) return c.createPublicKey(sk).export({format:'der', type:'spki'}).subarray(-32);
    return c.sign(null, msg, sk);
  } finally { der.fill(0); }
}

function wallet_words(op, kn, k, n, m) {
  const key = new Uint8Array(32);
  try {
    if (kn !== 32 || k.length < 8 || n > 4*m.length || op > 3 ||
        (op === 3 ? n > 1232 : n !== (op === 1 ? 32 : 0))) return io_fail(22);
    for (let j = 0; j < kn; j++) key[j] = k[j>>2] >>> (8*(j%4));
    const msg = Uint8Array.from({length: n}, (_, j) => m[j>>2] >>> (8*(j%4)));
    const out = op < 2 ? wallet_secp(op, key, msg) : wallet_ed(op, key, msg);
    if (!out) return io_fail(22);
    const words = Array(out.length === 65 ? 32 : out.length/4).fill(0);
    for (let j = 0; j < out.length; j++) words[j>>2] = (words[j>>2] | out[j] << (8*(j%4))) >>> 0;
    return io_done(io_tup(out.length, words));
  } finally { key.fill(0); k.fill(0); }
}

io_eff(CID(wallet.words), wallet_words);

function wc_key(op, seed, data) {
  const { dlopen, ptr } = require('bun:ffi');
  const failure = () => ({ $: CID(Fail), error: io_tup(1, 'Invalid transport key') });
  if (!/^[a-fA-F0-9]{64}$/.test(seed) || (op === 1 && !/^[a-fA-F0-9]{64}$/.test(data))) return failure();
  const lib = dlopen(process.env.BEND_LIBSODIUM || (process.platform === 'darwin' ? 'libsodium.dylib' : 'libsodium.so'), {
    sodium_init: { args: [], returns: 'i32' },
    crypto_scalarmult_base: { args: ['ptr','ptr'], returns: 'i32' },
    crypto_scalarmult: { args: ['ptr','ptr','ptr'], returns: 'i32' },
    crypto_sign_seed_keypair: { args: ['ptr','ptr','ptr'], returns: 'i32' },
    crypto_sign_detached: { args: ['ptr','ptr','ptr','u64','ptr'], returns: 'i32' },
  });
  const s = lib.symbols, key = Buffer.from(seed,'hex'), input = Buffer.from(data,op === 1 ? 'hex' : 'utf8');
  const secret = Buffer.alloc(64), out = Buffer.alloc(op === 3 ? 64 : 32);
  try {
    if (s.sodium_init() < 0) return failure();
    const rc = op === 0 ? s.crypto_scalarmult_base(ptr(out),ptr(key)) :
      op === 1 ? s.crypto_scalarmult(ptr(out),ptr(key),ptr(input)) :
      s.crypto_sign_seed_keypair(ptr(out),ptr(secret),ptr(key)) ||
      (op === 2 ? 0 : s.crypto_sign_detached(ptr(out),null,ptr(input),input.length,ptr(secret)));
    return rc ? failure() : io_done(out.toString('hex'));
  } finally {
    for (const buffer of [key, input, secret, out]) buffer.fill(0);
    lib.close();
  }
}
io_eff(CID(wc.key),wc_key);

function wc_ballot(file, text) {
  try {
    require('node:fs').writeFileSync(file, text, {flag: 'wx', mode: 0o600});
    return io_done(0);
  } catch {
    return {$: CID(Fail), error: io_tup(1, 'Cannot create a new private ballot file')};
  }
}
io_eff(CID(wc.ballot),wc_ballot);

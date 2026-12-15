#ifdef CID(recover.words)
#include <dlfcn.h>

static Term recover_words_run(Env e, Term *f, IoWork *w) {
  Term buf = f[1];
  unsigned char input[97], sig[65], pub[64], out[65];
  bool valid = f[0] == 97 && term_tag(buf) == TAG_BUF && blk_cls(buf) >= 5;
  if (valid) {
    u64 loc = blk_loc(e.mem, buf);
    for (int j = 0; j < 97; j++) input[j] = blk_read(e.mem, false, loc, j / 4) >> (8 * (j % 4));
  }
  term_drop(e, buf);
  if (!valid || input[96] > 1) return io_fail(e, 22, "Invalid recovery input");
  const char *override = getenv("BEND_LIBSECP256K1");
  const char *paths[] = {"/opt/homebrew/opt/secp256k1/lib/libsecp256k1.dylib", "/usr/local/opt/secp256k1/lib/libsecp256k1.dylib", "libsecp256k1.dylib", "libsecp256k1.so", NULL};
  void *lib = override ? dlopen(override, RTLD_NOW | RTLD_LOCAL) : NULL;
  for (int j = 0; !override && !lib && paths[j]; j++) lib = dlopen(paths[j], RTLD_NOW | RTLD_LOCAL);
  if (!lib) return io_fail(e, 1, "Missing libsecp256k1");
  void *(*create)(unsigned) = dlsym(lib, "secp256k1_context_create");
  void (*destroy)(void *) = dlsym(lib, "secp256k1_context_destroy");
  int (*parse)(const void *, void *, const unsigned char *, int) = dlsym(lib, "secp256k1_ecdsa_recoverable_signature_parse_compact");
  int (*recover)(const void *, void *, const void *, const unsigned char *) = dlsym(lib, "secp256k1_ecdsa_recover");
  int (*encode)(const void *, unsigned char *, size_t *, const void *, unsigned) = dlsym(lib, "secp256k1_ec_pubkey_serialize");
  void *ctx = create && destroy ? create(1) : NULL;
  size_t len = sizeof out;
  valid = ctx && parse && recover && encode && parse(ctx, sig, input + 32, input[96]) && recover(ctx, pub, sig, input) && encode(ctx, out, &len, pub, 2) && len == 65;
  if (ctx) destroy(ctx);
  dlclose(lib);
  if (!valid) return io_fail(e, 22, "Invalid EVM signature");
  Term zero = 0, result = blk_new(e, false, 4, 0, 1, &zero);
  u64 loc = blk_loc(e.mem, result);
  for (int j = 1; j < 65; j += 4) {
    u32 x = out[j] | (u32)out[j+1] << 8 | (u32)out[j+2] << 16 | (u32)out[j+3] << 24;
    blk_write(e.mem, false, loc, j / 4, x);
  }
  return io_done(e, io_tup(e, 64, result));
}
static void __attribute__((constructor)) recover_words_use(void) {
  io_eff(CID(recover.words), recover_words_run);
}
#endif

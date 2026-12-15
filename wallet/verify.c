#ifdef CID(verify.words)
#include <dlfcn.h>

static Term verify_words_run(Env e, Term *f, IoWork *w) {
  u32 n = f[0];
  Term buf = f[1];
  unsigned char bytes[32 + 1232];
  bool valid = n > 96 && n <= sizeof bytes && term_tag(buf) == TAG_BUF && n <= (4ull << blk_cls(buf));
  if (valid) {
    u64 loc = blk_loc(e.mem, buf);
    for (u32 j = 0; j < n; j++) bytes[j] = blk_read(e.mem, false, loc, j / 4) >> (8 * (j % 4));
  }
  term_drop(e, buf);
  if (!valid) return io_fail(e, 22, "Invalid Ed25519 input");
  const char *override = getenv("BEND_LIBSODIUM");
  const char *paths[] = {"/opt/homebrew/opt/libsodium/lib/libsodium.dylib", "/usr/local/opt/libsodium/lib/libsodium.dylib", "libsodium.dylib", "libsodium.so", NULL};
  void *lib = override ? dlopen(override, RTLD_NOW | RTLD_LOCAL) : NULL;
  for (int j = 0; !override && !lib && paths[j]; j++) lib = dlopen(paths[j], RTLD_NOW | RTLD_LOCAL);
  if (!lib) return io_fail(e, 1, "Missing libsodium");
  int (*init)(void) = dlsym(lib, "sodium_init");
  int (*verify)(const unsigned char *, const unsigned char *, unsigned long long, const unsigned char *) = dlsym(lib, "crypto_sign_verify_detached");
  valid = init && verify && init() >= 0 && verify(bytes + 32, bytes + 96, n - 96, bytes) == 0;
  dlclose(lib);
  return valid ? io_done(e, 1) : io_fail(e, 22, "Invalid Ed25519 signature");
}
static void __attribute__((constructor)) verify_words_use(void) {
  io_eff(CID(verify.words), verify_words_run);
}
#endif

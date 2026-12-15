#ifdef CID(spl.curve)
#include <dlfcn.h>

static Term spl_curve_run(Env e, Term *f, IoWork *w) {
  Term buf = f[0];
  unsigned char p[32], out[32], identity[32] = {1};
  bool ok = term_tag(buf) == TAG_BUF && blk_cls(buf) >= 3;
  if (ok) {
    u64 loc = blk_loc(e.mem, buf);
    for (u32 j = 0; j < 32; j++) p[j] = blk_read(e.mem, false, loc, j / 4) >> (8 * (j % 4));
  }
  term_drop(e, buf);
  if (!ok) return io_fail(e, 22, "Invalid PDA digest");
  const char *override = getenv("BEND_LIBSODIUM");
  const char *paths[] = {"/opt/homebrew/opt/libsodium/lib/libsodium.dylib", "/usr/local/opt/libsodium/lib/libsodium.dylib", "libsodium.dylib", "libsodium.so", NULL};
  void *lib = override ? dlopen(override, RTLD_NOW | RTLD_LOCAL) : NULL;
  for (int i = 0; !override && !lib && paths[i]; i++) lib = dlopen(paths[i], RTLD_NOW | RTLD_LOCAL);
  if (!lib) return io_fail(e, 1, "Missing libsodium");
  int (*init)(void) = dlsym(lib, "sodium_init");
  int (*add)(unsigned char *, const unsigned char *, const unsigned char *) = dlsym(lib, "crypto_core_ed25519_add");
  ok = init && add && init() >= 0;
  // Solana tests decompression, not prime-subgroup membership.
  int on_curve = ok && add(out, p, identity) == 0;
  dlclose(lib);
  return ok ? io_done(e, on_curve) : io_fail(e, 1, "Missing Ed25519 operation");
}
static void __attribute__((constructor)) spl_curve_use(void) {
  io_eff(CID(spl.curve), spl_curve_run);
}
#endif

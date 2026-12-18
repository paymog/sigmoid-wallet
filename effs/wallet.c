#ifdef CID(wallet.words)
#include <dlfcn.h>
#include <unistd.h>
#ifdef __APPLE__
#include <sys/random.h>
#endif

static void wallet_clear(unsigned char *p, size_t n) {
  volatile unsigned char *v = p;
  while (n--) *v++ = 0;
}

static void *wallet_library(const char *override, const char **names) {
  if (override) return dlopen(override, RTLD_NOW | RTLD_LOCAL);
  for (; *names; names++) {
    void *lib = dlopen(*names, RTLD_NOW | RTLD_LOCAL);
    if (lib) return lib;
  }
  return NULL;
}

static int wallet_secp(u32 op, unsigned char *key, unsigned char *msg, unsigned char *out) {
  const char *paths[] = {"/opt/homebrew/opt/secp256k1/lib/libsecp256k1.dylib",
    "/usr/local/opt/secp256k1/lib/libsecp256k1.dylib", "libsecp256k1.dylib", "libsecp256k1.so", NULL};
  void *lib = wallet_library(getenv("BEND_LIBSECP256K1"), paths);
  if (!lib) return 0;
  void *(*create)(unsigned) = dlsym(lib, "secp256k1_context_create");
  void (*destroy)(void *) = dlsym(lib, "secp256k1_context_destroy");
  int (*blind)(void *, const unsigned char *) = dlsym(lib, "secp256k1_context_randomize");
  int (*pub)(const void *, void *, const unsigned char *) = dlsym(lib, "secp256k1_ec_pubkey_create");
  int (*encode)(const void *, unsigned char *, size_t *, const void *, unsigned) = dlsym(lib, "secp256k1_ec_pubkey_serialize");
  int (*sign)(const void *, void *, const unsigned char *, const unsigned char *, void *, const void *) = dlsym(lib, "secp256k1_ecdsa_sign_recoverable");
  int (*compact)(const void *, unsigned char *, int *, const void *) = dlsym(lib, "secp256k1_ecdsa_recoverable_signature_serialize_compact");
  unsigned char seed[32], tmp[65];
  int len = 0;
  void *ctx = create && destroy && blind ? create(1) : NULL;
  if (ctx && !getentropy(seed, sizeof seed) && blind(ctx, seed)) {
    if (op == 0) {
      size_t size = 65;
      if (pub && encode && pub(ctx, tmp, key) && encode(ctx, out, &size, tmp, 2) && size == 65) len = 65;
    } else {
      int id;
      if (sign && compact && sign(ctx, tmp, msg, key, NULL, NULL) && compact(ctx, out, &id, tmp) && (unsigned)id < 2) {
        out[64] = id;
        len = 65;
      }
    }
  }
  wallet_clear(seed, sizeof seed);
  if (ctx) destroy(ctx);
  dlclose(lib);
  return len;
}

static int wallet_ed(u32 op, unsigned char *key, unsigned char *msg, u32 n, unsigned char *out) {
  const char *paths[] = {"/opt/homebrew/opt/libsodium/lib/libsodium.dylib",
    "/usr/local/opt/libsodium/lib/libsodium.dylib", "libsodium.dylib", "libsodium.so", NULL};
  void *lib = wallet_library(getenv("BEND_LIBSODIUM"), paths);
  if (!lib) return 0;
  int (*init)(void) = dlsym(lib, "sodium_init");
  int (*pair)(unsigned char *, unsigned char *, const unsigned char *) = dlsym(lib, "crypto_sign_seed_keypair");
  int (*sign)(unsigned char *, unsigned long long *, const unsigned char *, unsigned long long, const unsigned char *) = dlsym(lib, "crypto_sign_detached");
  unsigned char sk[64];
  int len = 0;
  if (init && pair && sign && init() >= 0 && !pair(out, sk, key)) {
    if (op == 2) len = 32;
    else if (!sign(out, NULL, msg, n, sk)) len = 64;
  }
  wallet_clear(sk, sizeof sk);
  dlclose(lib);
  return len;
}

static bool wallet_unpack(Env e, Term buf, u32 n, unsigned char *out) {
  if (term_tag(buf) != TAG_BUF || n > (4ull << blk_cls(buf))) return false;
  u64 loc = blk_loc(e.mem, buf);
  for (u32 i = 0; i < n; i++) out[i] = blk_read(e.mem, false, loc, i / 4) >> (8 * (i % 4));
  return true;
}

static Term wallet_words_run(Env e, Term *f, IoWork *w) {
  u32 op = f[0], kn = f[1], n = f[3];
  unsigned char key[32], msg[1232], out[68] = {0};
  bool valid = kn == 32 && op <= 3 && (op == 3 ? n <= sizeof msg : n == (op == 1 ? 32 : 0))
    && wallet_unpack(e, f[2], kn, key) && wallet_unpack(e, f[4], n, msg);
  if (term_tag(f[2]) == TAG_BUF) {
    u64 loc = blk_loc(e.mem, f[2]);
    wallet_clear((unsigned char *)blk_ptr(e.mem, loc, 0), 4ull << blk_cls(f[2]));
  }
  term_drop(e, f[2]);
  term_drop(e, f[4]);
  int len = 0;
  if (valid) len = op < 2 ? wallet_secp(op, key, msg, out) : wallet_ed(op, key, msg, n, out);
  wallet_clear(key, sizeof key);
  if (!len) return io_fail(e, 1, op < 2 ? "Check libsecp256k1 with recovery support and key" : "Check libsodium and Ed25519 input");
  Term zero = 0;
  Term buf = blk_new(e, false, len == 65 ? 5 : len == 64 ? 4 : 3, 0, 1, &zero);
  u64 loc = blk_loc(e.mem, buf);
  for (int i = 0; i < len; i += 4) {
    u32 x = out[i] | (u32)out[i+1] << 8 | (u32)out[i+2] << 16 | (u32)out[i+3] << 24;
    blk_write(e.mem, false, loc, i / 4, x);
  }
  return io_done(e, io_tup(e, len, buf));
}

static void __attribute__((constructor)) wallet_words_use(void) {
  io_eff(CID(wallet.words), wallet_words_run);
}
#endif

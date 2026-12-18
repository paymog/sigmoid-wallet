#ifdef CID(entropy.words)
#include <unistd.h>
#include <sys/random.h>

static Term entropy_words_run(Env e, Term *f, IoWork *w) {
  u32 n = f[0];
  if (n != 16 && n != 32) return io_fail(e, 1, "Invalid entropy length");
  u32 words[8];
  int failed = getentropy(words, n);
  Term buf = 0;
  if (!failed) {
    Term zero = 0;
    buf = blk_new(e, false, n == 16 ? 2 : 3, 0, 1, &zero);
    u64 loc = blk_loc(e.mem, buf);
    for (u32 i = 0; i < n / 4; i++) blk_write(e.mem, false, loc, i, words[i]);
  }
  for (u32 i = 0; i < 8; i++) ((volatile u32 *)words)[i] = 0;
  if (failed) return io_fail(e, 1, "OS entropy unavailable");
  return io_done(e, io_tup(e, n, buf));
}

static void __attribute__((constructor)) entropy_words_use(void) {
  io_eff(CID(entropy.words), entropy_words_run);
}
#endif

#ifdef CID(now)
#include <time.h>

static Term sigmoid_now(Env e, Term *f, IoWork *w) {
  time_t seconds = time(NULL);
  if (seconds < 0) {
    fputs("System clock unavailable\n", stderr);
    exit(1);
  }
  return (Term)seconds;
}

static void __attribute__((constructor)) sigmoid_clock_use(void) {
  io_eff(CID(now), sigmoid_now);
}
#endif

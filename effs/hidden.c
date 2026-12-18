#ifdef CID(tty.read)
#include <errno.h>
#include <fcntl.h>
#include <sys/select.h>
#include <pthread.h>
#include <signal.h>
#include <string.h>
#include <termios.h>
#include <unistd.h>

static const int hidden_signals[] = {SIGHUP, SIGINT, SIGQUIT, SIGTERM, SIGTSTP, SIGTTIN, SIGTTOU};
static _Atomic bool hidden_interrupted;

static void hidden_interrupt(int sig) {
  (void)sig;
  hidden_interrupted = true;
}

static void hidden_clear(unsigned char *buf, size_t n) {
  volatile unsigned char *p = buf;
  while (n--) *p++ = 0;
}

static bool hidden_utf8(const unsigned char *p, size_t n) {
  for (size_t i = 0; i < n;) {
    unsigned b = p[i++];
    if (!b) return false;
    if (b < 0x80) continue;
    if (b < 0xc2 || b > 0xf4) return false;
    size_t tail = b < 0xe0 ? 1 : b < 0xf0 ? 2 : 3;
    if (tail > n - i) return false;
    unsigned lo = b == 0xe0 ? 0xa0 : b == 0xf0 ? 0x90 : 0x80;
    unsigned hi = b == 0xed ? 0x9f : b == 0xf4 ? 0x8f : 0xbf;
    if (p[i] < lo || p[i] > hi) return false;
    i++;
    while (--tail) if ((p[i++] & 0xc0) != 0x80) return false;
  }
  return true;
}

static ssize_t hidden_line(int fd, const char *prompt, unsigned char *buf, size_t cap) {
  size_t len = strlen(prompt);
  if (hidden_interrupted || write(fd, prompt, len) != (ssize_t)len) return -1;
  while (!hidden_interrupted && tcgetpgrp(fd) == getpgrp()) {
    // Darwin poll reports POLLNVAL for /dev/tty. Recheck signals sent to other workers.
    fd_set input;
    FD_ZERO(&input);
    FD_SET(fd, &input);
    struct timeval timeout = {0, 100000};
    int ready = select(fd + 1, &input, NULL, NULL, &timeout);
    if (!ready) continue;
    if (ready < 0) return -1;
    ssize_t n = read(fd, buf, cap);
    if (n <= 0 || buf[n - 1] != '\n' || !hidden_utf8(buf, n - 1)) return -1;
    if (write(fd, "\n", 1) != 1) return -1;
    return n - 1;
  }
  return -1;
}

static Term hidden_read_run(Env e, Term *f, IoWork *w) {
  u32 len = f[0];
  if (len > 512 || term_tag(f[1]) != TAG_BUF || len > (4ull << blk_cls(f[1]))) {
    term_drop(e, f[1]);
    return io_fail(e, EINVAL, "Invalid terminal input length");
  }
  unsigned char expected[512];
  u64 loc = blk_loc(e.mem, f[1]);
  for (u32 i = 0; i < len; i++) expected[i] = blk_read(e.mem, false, loc, i / 4) >> (8 * (i % 4));
  hidden_clear((unsigned char *)blk_ptr(e.mem, loc, 0), len);
  term_drop(e, f[1]);
  int fd = open("/dev/tty", O_RDWR | O_NOCTTY | O_NONBLOCK | O_CLOEXEC);
  if (fd < 0) {
    hidden_clear(expected, sizeof expected);
    return io_fail(e, errno, "A controlling terminal is required to read secrets");
  }
  unsigned char phrase[513], pass[513];
  struct termios saved, hidden;
  struct sigaction old[sizeof hidden_signals / sizeof *hidden_signals];
  struct sigaction action = {.sa_handler = hidden_interrupt};
  size_t installed = 0;
  ssize_t a = -1, b = -1;
  bool restore = false;
  hidden_interrupted = 0;
  sigemptyset(&action.sa_mask);
  if (fd < FD_SETSIZE && tcgetpgrp(fd) == getpgrp() && tcgetattr(fd, &saved) == 0) {
    for (; installed < sizeof old / sizeof *old; installed++) {
      if (sigaction(hidden_signals[installed], &action, &old[installed]) < 0) break;
    }
    if (installed == sizeof old / sizeof *old && !hidden_interrupted) {
      hidden = saved;
      hidden.c_iflag &= ~(IGNCR | INLCR | ISTRIP | PARMRK | IXON);
#ifdef IUCLC
      hidden.c_iflag &= ~IUCLC;
#endif
      hidden.c_iflag |= ICRNL;
      hidden.c_lflag &= ~(ECHO | ECHONL | IEXTEN | NOFLSH);
#ifdef EXTPROC
      hidden.c_lflag &= ~EXTPROC;
#endif
      hidden.c_lflag |= ICANON | ISIG;
      hidden.c_cc[VEOF] = 4;
      hidden.c_cc[VINTR] = 3;
      restore = true;
      if (tcsetattr(fd, TCSAFLUSH, &hidden) == 0 && tcgetattr(fd, &hidden) == 0
          && !(hidden.c_lflag & (ECHO | ECHONL)) && (hidden.c_lflag & ICANON)) {
        if (len) {
          const char *notice = "Write these words down privately. Every passphrase selects a different wallet. Back it up separately if used.\n";
          if (write(fd, notice, strlen(notice)) == (ssize_t)strlen(notice)
              && write(fd, expected, len) == (ssize_t)len) {
            a = hidden_line(fd, "\nRetype all words: ", phrase, sizeof phrase);
            if (a == (ssize_t)len && !memcmp(phrase, expected, len)) b = 0;
          }
        } else {
          a = hidden_line(fd, "Mnemonic: ", phrase, sizeof phrase);
          if (a > 0) b = hidden_line(fd, "Passphrase (optional): ", pass, sizeof pass);
        }
      }
    }
  }

  if (restore) {
    sigset_t mask, previous;
    sigemptyset(&mask);
    sigaddset(&mask, SIGTTOU);
    int blocked = pthread_sigmask(SIG_BLOCK, &mask, &previous);
    int status;
    do { status = tcsetattr(fd, TCSAFLUSH, &saved); } while (!blocked && status < 0 && errno == EINTR);
    if (!blocked) pthread_sigmask(SIG_SETMASK, &previous, NULL);
    if (status < 0) b = -1;
  }
  if (close(fd) < 0) b = -1;
  while (installed) {
    installed--;
    if (sigaction(hidden_signals[installed], &old[installed], NULL) < 0) b = -1;
  }
  Term result = a > 0 && b >= 0 && !hidden_interrupted
    ? io_done(e, io_tup(e, io_str(e, (char *)phrase, len ? 0 : a), io_str(e, (char *)pass, b)))
    : io_fail(e, EIO, len ? "Mnemonic confirmation failed" : "Cannot read secrets from controlling terminal");
  hidden_clear(expected, sizeof expected);
  hidden_clear(phrase, sizeof phrase);
  hidden_clear(pass, sizeof pass);
  return result;
}

static void __attribute__((constructor)) hidden_read_use(void) {
  io_eff(CID(tty.read), hidden_read_run);
}
#endif

#ifdef CID(mcp.chunk)
#include <sys/wait.h>
#include <unistd.h>
#include <errno.h>
#include <dlfcn.h>

static Term mcp_chunk(Env e, Term *f, IoWork *w) {
  unsigned char bytes[1024] = {0};
  ssize_t n;
  do n = read(STDIN_FILENO, bytes, sizeof bytes); while (n < 0 && errno == EINTR);
  if (n < 0) return io_fail(e, errno, "stdin");
  Term zero = 0, a = blk_new(e, false, 8, 0, 1, &zero);
  u64 loc = blk_loc(e.mem, a);
  for (int i = 0; i < n; i += 4) {
    u32 v = bytes[i] | (u32)bytes[i+1]<<8 | (u32)bytes[i+2]<<16 | (u32)bytes[i+3]<<24;
    blk_write(e.mem, false, loc, i/4, v);
  }
  return io_done(e, io_tup(e, n, a));
}

// Enable URI mode before the binding initializes SQLite in this child. Fail closed.
static Term mcp_uri(Env e, Term *f, IoWork *w) {
  const char *paths[] = {"/usr/lib/libsqlite3.dylib", "/opt/homebrew/opt/sqlite/lib/libsqlite3.dylib",
                         "libsqlite3.dylib", "libsqlite3.so.0", NULL};
  const char *over = getenv("BEND_LIBSQLITE");
  void *lib = over ? dlopen(over, RTLD_NOW | RTLD_LOCAL) : NULL;
  for (int i = 0; !lib && paths[i]; ++i) lib = dlopen(paths[i], RTLD_NOW | RTLD_LOCAL);
  int (*config)(int, ...) = lib ? dlsym(lib, "sqlite3_config") : NULL;
  if (!config || config(17 /* SQLITE_CONFIG_URI */, 1) != 0) return io_fail(e, 1, "SQLite URI unavailable");
  u64 n;
  char *path = io_cstr(e, f[0], &n);
  char *uri = io_mem(malloc(3*n + 14));
  memcpy(uri, "file:", 5);
  size_t pos = 5;
  for (size_t i = 0; i < n; i++) {
    unsigned char c = path[i];
    if (c == '?' || c == '#' || c == '%' || c == '/') {
      snprintf(uri + pos, 4, "%%%02X", c);
      pos += 3;
    } else uri[pos++] = c;
  }
  memcpy(uri + pos, "?mode=ro", 9);
  Term result = io_done(e, io_str(e, uri, pos + 8));
  free(path);
  free(uri);
  return result;
}

// Reader failures print and exit. Only release one complete successful child reply.
static Term mcp_worker(Env e, Term *f, IoWork *w) {
  int fd[2];
  if (pipe(fd)) return io_done(e, 2);
  fflush(stdout);
  pid_t pid = fork();
  if (pid == 0) {
    alarm(30);
    close(fd[0]);
    if (dup2(fd[1], STDOUT_FILENO) < 0) _exit(1);
    close(fd[1]);
    return io_done(e, 0);
  }
  close(fd[1]);
  char data[65537];
  size_t len = 0;
  while (len < sizeof data) {
    ssize_t n = read(fd[0], data + len, sizeof data - len);
    if (n == 0) break;
    if (n < 0) {
      if (errno == EINTR) continue;
      len = 0;
      break;
    }
    len += n;
  }
  close(fd[0]);
  if (pid < 0) return io_done(e, 2);
  int status;
  pid_t done;
  do done = waitpid(pid, &status, 0); while (done < 0 && errno == EINTR);
  if (done != pid || !WIFEXITED(status) || WEXITSTATUS(status) || !len || len == sizeof data ||
      data[len-1] != '\n' || memchr(data, '\n', len-1)) return io_done(e, 2);
  fwrite(data, 1, len, stdout);
  fflush(stdout);
  return io_done(e, 1);
}

static Term mcp_print(Env e, Term *f, IoWork *w) {
  u64 n;
  char *s = io_cstr(e, f[0], &n);
  if (n >= 65536) _exit(1);
  fwrite(s, 1, n, stdout);
  free(s);
  putchar('\n');
  fflush(stdout);
  if (f[1]) _exit(0);
  return io_done(e, term_pak(CID(Unit), 0));
}

static void __attribute__((constructor)) mcp_use(void) {
  io_eff(CID(mcp.chunk), mcp_chunk);
  io_eff(CID(mcp.uri), mcp_uri);
  io_eff(CID(mcp.worker), mcp_worker);
  io_eff(CID(mcp.print), mcp_print);
}
#endif

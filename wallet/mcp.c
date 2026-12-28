#ifdef CID(mcp.chunk)
#include <sys/wait.h>
#include <unistd.h>
#include <errno.h>
#include <dlfcn.h>
#include <fcntl.h>
#include <dirent.h>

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
  memcpy(uri + pos, f[1] ? "?mode=rw" : "?mode=ro", 9);
  Term result = io_done(e, io_str(e, uri, pos + 8));
  free(path);
  free(uri);
  return result;
}

static char mcp_dir[] = "/tmp/sigmoid-mcp-XXXXXX";
static FILE *mcp_reply;

static Term mcp_copy(Env e, Term *f, IoWork *w) {
  return io_done(e, io_str(e, mcp_dir, strlen(mcp_dir)));
}

static void mcp_cleanup(void) {
  DIR *dir = opendir(mcp_dir);
  if (!dir) return;
  struct dirent *entry;
  while ((entry = readdir(dir))) {
    if (strcmp(entry->d_name, ".") && strcmp(entry->d_name, ".."))
      unlinkat(dirfd(dir), entry->d_name, 0);
  }
  closedir(dir);
  rmdir(mcp_dir);
}

// Only fixed categories cross the boundary, never a CLI diagnostic or node response.
static int mcp_refusal(FILE *errors) {
  char text[4096];
  rewind(errors);
  text[fread(text, 1, sizeof text - 1, errors)] = 0;
  if (strstr(text,"Request intent conflict")) return 11;
  if (strstr(text,"Missing granted profile")) return 12;
  if (strstr(text,"Insufficient") || strstr(text,"insufficient") || strstr(text,"Cannot fund payment")) return 3;
  if (strstr(text,"genesis") || strstr(text,"chain ID") || strstr(text,"anchor is not canonical")) return 4;
  if (strstr(text,"Gas budget") || strstr(text,"fee cap") || strstr(text,"Rate below")) return 5;
  if (strstr(text,"imulation failed") || strstr(text,"Gas estimation failed") || strstr(text,"rejected request")) return 6;
  if (strstr(text,"transport failed") || strstr(text,"timed out") || strstr(text,"RPC response")) return 7;
  if (strstr(text,"No simulation for this chain")) return 9;
  if (strstr(text,"No synced snapshot")) return 10;
  return 8;
}

// Only mcp.print has the reply pipe. CLI stdout can contain a signable payload.
static Term mcp_worker(Env e, Term *f, IoWork *w) {
  int fd[2];
  if (pipe(fd)) return io_done(e, 2);
  int live = f[0] != 0, preview = f[0] == 1;
  FILE *errors = NULL;
  if (live && (!(errors = tmpfile()) || (preview && !mkdtemp(mcp_dir)))) {
    if (errors) fclose(errors);
    close(fd[0]);
    close(fd[1]);
    return io_done(e, 8);
  }
  fflush(stdout);
  pid_t pid = fork();
  if (pid == 0) {
    alarm(30);
    close(fd[0]);
    if (fcntl(fd[1], F_SETFD, FD_CLOEXEC) < 0 || !(mcp_reply = fdopen(fd[1], "w")) ||
        !freopen("/dev/null", "w", stdout) ||
        dup2(errors ? fileno(errors) : STDOUT_FILENO, STDERR_FILENO) < 0) _exit(1);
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
  int status = 0, failure = 2;
  pid_t done = -1;
  if (pid > 0) {
    do done = waitpid(pid, &status, 0); while (done < 0 && errno == EINTR);
  }
  if (preview) {
    mcp_cleanup();
    strcpy(mcp_dir, "/tmp/sigmoid-mcp-XXXXXX");
  }
  if (live) {
    failure = WIFSIGNALED(status) && WTERMSIG(status) == SIGALRM ? 7 : mcp_refusal(errors);
    fclose(errors);
  }
  if (done < 0 || !WIFEXITED(status) || WEXITSTATUS(status) || !len || len == sizeof data ||
      data[len-1] != '\n' || memchr(data, '\n', len-1)) return io_done(e, failure);
  fwrite(data, 1, len, stdout);
  fflush(stdout);
  return io_done(e, 1);
}

static Term mcp_print(Env e, Term *f, IoWork *w) {
  u64 n;
  char *s = io_cstr(e, f[0], &n);
  if (n >= 65536) _exit(1);
  FILE *out = f[1] ? mcp_reply : stdout;
  fwrite(s, 1, n, out);
  free(s);
  fputc('\n', out);
  fflush(out);
  if (f[1]) _exit(0);
  return io_done(e, term_pak(CID(Unit), 0));
}

static void __attribute__((constructor)) mcp_use(void) {
  io_eff(CID(mcp.chunk), mcp_chunk);
  io_eff(CID(mcp.uri), mcp_uri);
  io_eff(CID(mcp.worker), mcp_worker);
  io_eff(CID(mcp.copy), mcp_copy);
  io_eff(CID(mcp.print), mcp_print);
}
#endif

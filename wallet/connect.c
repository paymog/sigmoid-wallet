#include <dlfcn.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
#include <time.h>
#include <netdb.h>
#include <arpa/inet.h>

#ifdef CID(wc.millis)
static Term wc_millis(Env e, Term *f, IoWork *w) {
  struct timespec t;
  if (clock_gettime(CLOCK_MONOTONIC,&t)) return io_fail(e,1,"Clock unavailable");
  return io_done(e,(u32)((u64)t.tv_sec * 1000 + t.tv_nsec / 1000000));
}
static void __attribute__((constructor)) wc_millis_use(void) { io_eff(CID(wc.millis), wc_millis); }
#endif

#ifdef CID(wc.resolve)
static Term wc_resolve(Env e, Term *f, IoWork *w) {
  u64 n;
  char *name = io_cstr(e,f[0],&n), addr[INET_ADDRSTRLEN];
  struct addrinfo hints = {.ai_family=AF_INET, .ai_socktype=SOCK_STREAM}, *ai;
  int err = getaddrinfo(name,NULL,&hints,&ai);
  free(name);
  if (err) return io_fail(e,1,"Relay name lookup failed");
  const char *ok = inet_ntop(AF_INET,&((struct sockaddr_in *)ai->ai_addr)->sin_addr,addr,sizeof addr);
  freeaddrinfo(ai);
  return ok ? io_done(e,io_str(e,addr,strlen(addr))) : io_fail(e,1,"Invalid relay address");
}
static void __attribute__((constructor)) wc_resolve_use(void) { io_eff(CID(wc.resolve), wc_resolve); }
#endif

#ifdef CID(wc.key)
static Term wc_key(Env e, Term *f, IoWork *w) {
  const char *over = getenv("BEND_LIBSODIUM");
  const char *paths[] = {"/opt/homebrew/opt/libsodium/lib/libsodium.dylib", "/usr/local/opt/libsodium/lib/libsodium.dylib", "libsodium.dylib", "libsodium.so", NULL};
  void *lib = over ? dlopen(over, RTLD_NOW | RTLD_LOCAL) : NULL;
  for (int i = 0; !over && !lib && paths[i]; ++i) lib = dlopen(paths[i], RTLD_NOW | RTLD_LOCAL);
  if (!lib) return io_fail(e, 1, "Missing libsodium");
  int (*init)(void) = dlsym(lib, "sodium_init");
  int (*hex)(unsigned char *, size_t, const char *, size_t, const char *, size_t *, const char **) = dlsym(lib, "sodium_hex2bin");
  char *(*encode)(char *, size_t, const unsigned char *, size_t) = dlsym(lib, "sodium_bin2hex");
  int (*base)(unsigned char *, const unsigned char *) = dlsym(lib, "crypto_scalarmult_base");
  int (*mul)(unsigned char *, const unsigned char *, const unsigned char *) = dlsym(lib, "crypto_scalarmult");
  int (*pair)(unsigned char *, unsigned char *, const unsigned char *) = dlsym(lib, "crypto_sign_seed_keypair");
  int (*sign)(unsigned char *, unsigned long long *, const unsigned char *, unsigned long long, const unsigned char *) = dlsym(lib, "crypto_sign_detached");
  void (*wipe)(void *, size_t) = dlsym(lib, "sodium_memzero");
  if (!wipe) {
    dlclose(lib);
    return io_fail(e,1,"Missing sodium_memzero");
  }
  unsigned char seed[32], peer[32], out[64], secret[64];
  char result[129];
  u64 n, m;
  char *key = io_cstr(e, f[1], &n), *data = io_cstr(e, f[2], &m);
  bool ok = init && hex && encode && base && mul && pair && sign && init() >= 0 && n == 64 && !hex(seed,32,key,n,NULL,NULL,NULL);
  if (ok) switch (f[0]) {
    case 0: ok = !base(out,seed); break;
    case 1: ok = m == 64 && !hex(peer,32,data,m,NULL,NULL,NULL) && !mul(out,seed,peer); break;
    case 2: ok = !pair(out,secret,seed); break;
    case 3: ok = !pair(out,secret,seed) && !sign(out,NULL,(unsigned char *)data,m,secret); break;
    default: ok = false;
  }
  if (ok) encode(result,sizeof result,out,f[0] == 3 ? 64 : 32);
  Term reply = ok ? io_done(e,io_str(e,result,strlen(result))) : io_fail(e,1,"Invalid transport key");
  wipe(seed,sizeof seed);
  wipe(peer,sizeof peer);
  wipe(out,sizeof out);
  wipe(secret,sizeof secret);
  wipe(result,sizeof result);
  wipe(key,n);
  wipe(data,m);
  free(key);
  free(data);
  dlclose(lib);
  return reply;
}
static void __attribute__((constructor)) wc_key_use(void) { io_eff(CID(wc.key), wc_key); }
#endif

#ifdef CID(wc.guard)
// Hold the lock across relay reads and writes. SQLite's own locks end at commit.
static Term wc_guard(Env e, Term *f, IoWork *w) {
  u64 n;
  char *path = io_cstr(e,f[0],&n);
  umask(077);
  alarm(30);
  int fd = n && strncmp(path,"file:",5) && strcmp(path,":memory:") ? open(path,O_CREAT|O_RDWR|O_NOFOLLOW|O_NONBLOCK,0600) : -1;
  free(path);
  struct stat st;
  unsigned char id[4];
  struct flock lock = {.l_type=F_WRLCK,.l_whence=SEEK_SET,.l_len=1};
  if (fd < 0 || fcntl(fd,F_SETLK,&lock) || fstat(fd,&st) || !S_ISREG(st.st_mode) || st.st_uid != geteuid() ||
      (st.st_mode & 0777) != 0600 || st.st_nlink != 1 || (st.st_size && (pread(fd,id,4,68) != 4 || memcmp(id,"SWC1",4))))
    return io_fail(e,1,"Need an unlocked private session file (0600)");
  return io_done(e,0);
}
static void __attribute__((constructor)) wc_guard_use(void) { io_eff(CID(wc.guard), wc_guard); }
#endif

#ifdef CID(wc.ballot)
static Term wc_ballot(Env e, Term *f, IoWork *w) {
  u64 n, len;
  char *path = io_cstr(e,f[0],&n), *text = io_cstr(e,f[1],&len);
  int fd = open(path,O_WRONLY|O_CREAT|O_EXCL|O_NOFOLLOW,0600);
  int ok = fd >= 0 && write(fd,text,len) == (ssize_t)len;
  if (fd >= 0 && close(fd)) ok = 0;
  if (fd >= 0 && !ok) unlink(path);
  free(path);
  free(text);
  return ok ? io_done(e,0) : io_fail(e,1,"Cannot create a new private ballot file");
}
static void __attribute__((constructor)) wc_ballot_use(void) { io_eff(CID(wc.ballot), wc_ballot); }
#endif

#ifdef CID(wc.uri)
static Term wc_uri(Env e, Term *f, IoWork *w) {
  char buf[1024];
  if (isatty(0)) return io_fail(e,1,"Pipe the pairing URI on standard input");
  size_t n = 0;
  int c;
  while ((c = getchar()) != EOF && c != '\n') {
    if (n == sizeof buf || c < 33 || c > 126) return io_fail(e,1,"Invalid URI");
    buf[n++] = c;
  }
  return io_done(e,io_str(e,buf,n));
}
static void __attribute__((constructor)) wc_uri_use(void) { io_eff(CID(wc.uri), wc_uri); }
#endif

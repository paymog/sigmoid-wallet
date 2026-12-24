#include <dlfcn.h>
#include <stdlib.h>
#include <string.h>

char *sigmoid_getenv(const char *name) {
    return strncmp(name, "BEND_LIB", 8) == 0 ? NULL : getenv(name);
}

void *sigmoid_dlopen(const char *name, int flags) {
    if (!name) return NULL;
    if (!strcmp(name, "libcrypto.3.dylib") || !strcmp(name, "libsodium.dylib") ||
        !strcmp(name, "libsecp256k1.dylib"))
        return dlopen(NULL, flags);
    if (!strcmp(name, "/usr/lib/libsqlite3.dylib"))
        return dlopen(name, flags);
    return NULL;
}

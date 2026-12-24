#!/usr/bin/env bash
# Usage: bash desktop/crypto.sh DIR
set -euo pipefail
mkdir -p "$1"
out=$(cd "$1" && pwd)
key=$(shasum -a 256 < "$0" | cut -d' ' -f1)
if [ -f "$out/$key" ] && (cd "$out" && shasum -a 256 -c "$key"); then
  exit 0
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
export MACOSX_DEPLOYMENT_TARGET=15.0
export CFLAGS='-O2 -arch arm64 -mmacosx-version-min=15.0'
jobs=$(sysctl -n hw.ncpu)

fetch() {
  curl -fsSL --retry 3 "$1" -o source.tar.gz
  echo "$2  source.tar.gz" | shasum -a 256 -c -
  tar -xzf source.tar.gz
}

fetch https://github.com/openssl/openssl/releases/download/openssl-3.6.5/openssl-3.6.5.tar.gz \
  a2157c2830efdec3788939b00c9b0638306d3f0bbb76dc4832ee503bb397df98
(
  cd openssl-3.6.5
  ./Configure darwin64-arm64-cc no-shared no-tests no-apps no-sock no-dso no-module no-engine no-autoload-config
  make -s -j"$jobs" build_generated
  make -s -j"$jobs" libcrypto.a
  cp libcrypto.a "$out/"
  cp LICENSE.txt "$out/OpenSSL.txt"
)

fetch https://github.com/bitcoin-core/secp256k1/archive/refs/tags/v0.8.0.tar.gz \
  eb52b0e9239dff7dc26be5f9623567141b8720ec47da29eb3c1e0a660d17c8bb
(
  cd secp256k1-0.8.0
  # Upstream has no version API. Put its release number in the library object.
  version=$(awk '$1 == "VERSION" {print $2; exit}' CMakeLists.txt)
  printf '__attribute__((used)) static const char version[] = "libsecp256k1 %s";\n' "$version" |
    cc $CFLAGS -DENABLE_MODULE_RECOVERY -DENABLE_MODULE_SCHNORRSIG -DENABLE_MODULE_EXTRAKEYS \
      -include src/secp256k1.c -x c -c - -o secp256k1.o
  cc $CFLAGS -c src/precomputed_ecmult.c src/precomputed_ecmult_gen.c
  ar rcs libsecp256k1.a secp256k1.o precomputed_ecmult.o precomputed_ecmult_gen.o
  cp libsecp256k1.a "$out/"
  cp COPYING "$out/secp256k1.txt"
)

fetch https://download.libsodium.org/libsodium/releases/libsodium-1.0.22.tar.gz \
  adbdd8f16149e81ac6078a03aca6fc03b592b89ef7b5ed83841c086191be3349
(
  cd libsodium-1.0.22
  ./configure --quiet --disable-shared --enable-static
  make -s -j"$jobs" -C src/libsodium
  cp src/libsodium/.libs/libsodium.a "$out/"
  cp LICENSE "$out/libsodium.txt"
)
cd "$out"
shasum -a 256 libcrypto.a libsecp256k1.a libsodium.a OpenSSL.txt secp256k1.txt libsodium.txt > "$key.tmp"
mv "$key.tmp" "$key"

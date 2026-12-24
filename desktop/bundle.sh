#!/usr/bin/env bash
# Builds Sigmoid.app for local use. Usage: desktop/bundle.sh [OUTDIR [DIR_WITH_HELPER_C]]
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
out=${1:-$root/desktop/target}
code=${2:-}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

export MACOSX_DEPLOYMENT_TARGET=15.0
crypto=$root/desktop/target/crypto
bash "$root/desktop/crypto.sh" "$crypto"

if [ -z "$code" ]; then
  code=$work
  bash "$root/desktop/emit.sh" view "$code"
  bash "$root/desktop/emit.sh" wallet "$code"
fi
for name in view wallet; do
  python3 - "$code/$name.c" > "$work/exports" <<'PY'
import ctypes, re, sys

sqlite = ctypes.CDLL('/usr/lib/libsqlite3.dylib')
with open(sys.argv[1]) as source:
    for line in source:
        if 'dlsym' not in line:
            continue
        symbol = re.search(r'dlsym\(\w+, "(\w+)"\)', line)
        if not symbol or line.count('dlsym') != 1:
            sys.exit(f'Unrecognized lookup: {line}')
        name = symbol[1]
        if name.startswith('sqlite3_'):
            getattr(sqlite, name)
        else:
            print('_' + name)
PY
  link=(-Wl,-dead_strip -Wl,-u,_OpenSSL_version -Wl,-u,_sodium_version_string)
  while read -r symbol; do
    link+=("-Wl,-u,$symbol" "-Wl,-exported_symbol,$symbol")
  done < "$work/exports"
  cc -std=c11 -O3 -arch arm64 -Ddlopen=sigmoid_dlopen -Dgetenv=sigmoid_getenv \
    -c "$code/$name.c" -o "$work/$name.o"
  cc -arch arm64 "$work/$name.o" "$root/desktop/loader.c" "${link[@]}" \
    "$crypto"/{libcrypto,libsodium,libsecp256k1}.a -o "$work/sigmoid-$name"
done
cargo build --release --locked --manifest-path "$root/desktop/Cargo.toml"

app=$work/Sigmoid.app/Contents
mkdir -p "$app/MacOS" "$app/Resources" "$out"
install -m 644 "$crypto"/{OpenSSL,libsodium,secp256k1}.txt "$app/Resources/"
install -m 755 "$root/desktop/target/release/sigmoid-desktop" "$work/sigmoid-view" "$work/sigmoid-wallet" "$app/MacOS/"
install -m 644 "$root/desktop/Info.plist" "$app/Info.plist"
for helper in sigmoid-view sigmoid-wallet; do
  codesign --force --options runtime --sign - "$app/MacOS/$helper"
done
codesign --force --options runtime --sign - "$work/Sigmoid.app"
rm -rf "$out/Sigmoid.app"
mv "$work/Sigmoid.app" "$out/"
python3 "$root/desktop/inspect_bundle.py" "$out/Sigmoid.app"

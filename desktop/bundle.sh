#!/usr/bin/env bash
# Builds Sigmoid.app for local use. Usage: desktop/bundle.sh [OUTDIR [DIR_WITH_HELPER_C]]
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
out=${1:-$root/desktop/target}
code=${2:-}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

if [ -z "$code" ]; then
  code=$work
  bash "$root/desktop/emit.sh" view "$code"
  bash "$root/desktop/emit.sh" wallet "$code"
fi
for name in view wallet; do
  cc -std=c11 -O3 "$code/$name.c" -o "$work/sigmoid-$name"
done
cargo build --release --locked --manifest-path "$root/desktop/Cargo.toml"

app=$work/Sigmoid.app/Contents
mkdir -p "$app/MacOS" "$out"
install -m 755 "$root/desktop/target/release/sigmoid-desktop" "$work/sigmoid-view" "$work/sigmoid-wallet" "$app/MacOS/"
install -m 644 "$root/desktop/Info.plist" "$app/Info.plist"
# Both helpers load OpenSSL 3 to compute plan identities.
for helper in sigmoid-view sigmoid-wallet; do
  codesign --force --options runtime --sign - --entitlements "$root/desktop/wallet.plist" "$app/MacOS/$helper"
done
codesign --force --options runtime --sign - "$work/Sigmoid.app"
rm -rf "$out/Sigmoid.app"
mv "$work/Sigmoid.app" "$out/"
python3 "$root/desktop/inspect_bundle.py" "$out/Sigmoid.app"

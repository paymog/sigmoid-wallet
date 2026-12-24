#!/usr/bin/env bash
# Builds Sigmoid.app for local use. Usage: desktop/bundle.sh [OUTDIR]
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
out=${1:-$root/desktop/target}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

(cd "$root" && mkdir "$work/view" && bash release/view.sh "$work/view")
(cd "$work/view" && bend view.bend -o sigmoid-view)
(cd "$root" && mkdir "$work/public" && bash release/public.sh "$work/public")
(cd "$work/public" && bend wallet.bend -o sigmoid-wallet)
cargo build --release --locked --manifest-path "$root/desktop/Cargo.toml"

app=$work/Sigmoid.app/Contents
mkdir -p "$app/MacOS" "$out"
install -m 755 "$root/desktop/target/release/sigmoid-desktop" "$work/view/sigmoid-view" "$work/public/sigmoid-wallet" "$app/MacOS/"
install -m 644 "$root/desktop/Info.plist" "$app/Info.plist"
# Both helpers load OpenSSL 3 to compute plan identities.
for helper in sigmoid-view sigmoid-wallet; do
  codesign --force --options runtime --sign - --entitlements "$root/desktop/wallet.plist" "$app/MacOS/$helper"
done
codesign --force --options runtime --sign - "$work/Sigmoid.app"
rm -rf "$out/Sigmoid.app"
mv "$work/Sigmoid.app" "$out/"
python3 "$root/desktop/inspect_bundle.py" "$out/Sigmoid.app"

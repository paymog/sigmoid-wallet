#!/usr/bin/env bash
# Builds Sigmoid.app for local use from the release app and the reader. Usage: desktop/bundle.sh [OUTDIR]
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
out=${1:-$root/desktop/target}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

(cd "$root" && mkdir "$work/view" && bash release/view.sh "$work/view")
(cd "$work/view" && bend view.bend -o sigmoid-view)
cargo build --release --locked --manifest-path "$root/desktop/Cargo.toml"

app=$work/Sigmoid.app/Contents
mkdir -p "$app/MacOS"
install -m 755 "$root/desktop/target/release/sigmoid-desktop" "$work/view/sigmoid-view" "$app/MacOS/"
install -m 644 "$root/desktop/Info.plist" "$app/Info.plist"
codesign --force --options runtime --sign - "$app/MacOS/sigmoid-view"
codesign --force --options runtime --sign - "$work/Sigmoid.app"
rm -rf "$out/Sigmoid.app"
mv "$work/Sigmoid.app" "$out/"
python3 "$root/desktop/inspect_bundle.py" "$out/Sigmoid.app"

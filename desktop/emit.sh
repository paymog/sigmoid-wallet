#!/usr/bin/env bash
# Writes the C code of one app helper. Usage: desktop/emit.sh view|wallet DIR
set -euo pipefail
name=$1
out=$2
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$(dirname "$0")/.."
case "$name" in
  view) bash release/view.sh "$work" ;;
  wallet) bash release/public.sh "$work" ;;
  *) echo "Unknown helper: $name" >&2; exit 2 ;;
esac
cd "$work"
bend "$name.bend" -o "$out/$name.c"

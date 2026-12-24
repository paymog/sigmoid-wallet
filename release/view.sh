#!/usr/bin/env bash
set -euo pipefail
tar cf - view.bend wallet/{queries,result,results,identity,plan,preview-read,preview-binding}.bend decoding.bend bitcoin/{tx,address}.bend \
  sol/{build,intent,message,address}.bend address.bend amount{,-word}.bend | tar xf - -C "$1"

#!/usr/bin/env bash
set -euo pipefail
tar cf - view.bend wallet/{queries,result,results,identity,plan}.bend decoding.bend bitcoin/{tx,address}.bend \
  sol/{build,intent,message,address}.bend address.bend amount{,-word}.bend | tar xf - -C "$1"

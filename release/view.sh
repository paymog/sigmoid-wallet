#!/usr/bin/env bash
set -euo pipefail
tar cf - view.bend wallet/{queries,result,results}.bend | tar xf - -C "$1"

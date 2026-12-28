#!/usr/bin/env bash
set -euo pipefail
tar cf - connect.bend wallet/{connect,connect-session,connect-relay,connect-crypto,identifier,result}.bend \
  wallet/connect.{c,js} evm/{intent,wire}.bend | tar xf - -C "$1"

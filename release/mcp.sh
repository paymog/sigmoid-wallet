#!/usr/bin/env bash
set -euo pipefail
tar cf - mcp.bend wallet/mcp.c wallet/{mcp-scope,saved-read,account,fee,identifier,identity,outcome,payment,plan,queries,replacement,result,settlement,status}.bend \
  bitcoin/{address,bip32,psbt,sighash,tx}.bend btc/intent.bend evm/{address,deposit,encode,grant,intent,policy,review,token,wire}.bend \
  hype/{address,amount,intent,policy}.bend sol/{address,asset,build,intent,message,policy,shape,token,wire}.bend spend/{facts,rules}.bend \
  address.bend amount{,-word,-ratio}.bend decoding{,-json}.bend input.bend | tar xf - -C "$1"

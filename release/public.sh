#!/usr/bin/env bash
set -euo pipefail
tar cf - --exclude='wallet/review*.bend' --exclude='wallet/connect*.bend' --exclude=wallet/results.bend wallet.bend wallet/*.bend wallet/{recover,verify}.{c,js} address.bend input.bend decoding{,-json}.bend \
  evm/vault.bend \
  bitcoin/{address,tx,bip32,sighash,psbt}.bend {btc,evm}/path.bend btc/{descriptor,intent}.bend evm/{swap,review-field,envelope,uniswap,intent,wire,encode,asset,token,deposit,grant,policy,address,review}.bend spend/{facts,rules}.bend \
  amount{,-word,-ratio}.bend preimage.bend hype/{intent,amount,asset,address,attempt}.bend sol/{address,asset,ata,build,checked,durable,durable-prepare,intent,message,nonce,policy,shape,token,wire,returned}.bend sol/curve.{c,js} | tar xf - -C "$1"

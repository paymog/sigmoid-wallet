#!/usr/bin/env bash
set -euo pipefail
tar cf - view.bend wallet/{allowance,allowances,queries,result,results,saved-read,identifier,identity,plan,preview-read,preview-binding,review,review-btc,account,evidence,fee,keypath,payment,outcome,settlement,status,replacement}.bend \
  wallet/{batch,abi,base-fees,base-saved,evm-domain,evm-batch,evm-budget,evm-reconcile,scale,ledger,reconcile}.bend bitcoin/{tx,address,bip32,psbt,sighash}.bend btc/{address,funding,intent,policy,spend}.bend \
  wallet/vault-plan.bend evm/vault.bend \
  evm/{address,asset,deposit,encode,grant,intent,policy,review,review-field,envelope,swap,token,uniswap,wire}.bend preimage.bend hype/{address,amount,intent,policy}.bend \
  sol/{address,asset,ata,build,durable,intent,message,policy,shape,token,wire}.bend sol/curve.{c,js} \
  spend/{allow,ceiling,decision,facts,ledger,quote,rules,second}.bend \
  address.bend amount{,-word,-ratio}.bend input.bend policy.bend decoding{,-json}.bend | tar xf - -C "$1"

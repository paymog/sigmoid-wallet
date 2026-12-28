#!/usr/bin/env bash
set -euo pipefail
tar cf - mcp.bend wallet/mcp.c wallet/{mcp-args,mcp-preview,mcp-request,mcp-scope,saved-read,identifier,identity,outcome,payment,plan,queries,replacement,result,settlement,status}.bend \
  wallet/{abi,account,allowance,allowances,approval,base-fees,base-oracle,base-saved,batch,batch-file,build,change,coins,control,core,cursor,delta,descriptors,discover,erc20,evidence}.bend \
  wallet/{evm,evm-batch,evm-budget,evm-domain,evm-family,evm-pay,evm-preview,evm-reserve,evm-speed,evm-speed-up,fee,funding,gap,hyper,hyper-pay,keypath,ledger}.bend \
  wallet/{multi,multifund,multikeys,origin,prepare,preview-binding,preview-read,preview-store,profile,psbt,public,quote,receipt,reserve,review,review-btc,rpc,scale,select,snapshot}.bend \
  wallet/{sol-budget,sol-history,sol-net,sol-nonce,sol-pay,sol-preview,sol-sync,spl,spl-pay,store,swap,swap-floor,swap-pay,swap-settlement,base-receipt,vault,vault-plan,vault-pay,token-pay,tracking,units,watch}.bend \
  bitcoin/{address,bip32,psbt,sighash,tx}.bend btc/{address,descriptor,funding,intent,path,policy,spend}.bend \
  evm/{address,asset,deposit,encode,grant,intent,path,policy,review,review-field,envelope,swap,token,uniswap,vault,wire}.bend preimage.bend hype/{address,amount,asset,intent,policy}.bend \
  sol/{address,asset,ata,build,checked,durable,durable-prepare,intent,message,nonce,policy,shape,token,wire}.bend sol/curve.{c,js} spend/{allow,ceiling,decision,facts,ledger,quote,rules,second}.bend \
  address.bend amount{,-word,-ratio}.bend decoding{,-json}.bend input.bend policy.bend | tar xf - -C "$1"

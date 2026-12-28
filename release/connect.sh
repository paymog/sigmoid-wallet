#!/usr/bin/env bash
set -euo pipefail
tar cf - connect.bend wallet/{connect,connect-session,connect-relay,connect-crypto,connect-call,connect-request,connect-plan,connect-reply,connect-answer,recover-words}.bend \
  wallet/{connect,recover}.{c,js} wallet/{abi,account,allowance,allowances,approval,base-fees,base-oracle,batch,change,core,erc20,evm-batch,evm-budget,evm-domain,evm-family,evm-pay,evm-reserve,evm,fee,identifier,identity,ledger,payment,plan,profile,queries,result,rpc,scale,snapshot,sol-history,store,token-pay,vault-plan,watch}.bend \
  evm/{address,asset,deposit,encode,envelope,grant,intent,path,policy,review-field,review,token,typed-json,typed-schema,typed,vault,vote,wire}.bend \
  {address,amount-ratio,amount-word,amount,decoding-json,decoding,input,preimage}.bend spend/{facts,rules}.bend \
  bitcoin/{address,bip32,sighash,tx}.bend btc/{intent,path}.bend hype/{amount,intent}.bend \
  sol/{address,asset,build,intent,message,policy,shape,token,wire}.bend | tar xf - -C "$1"

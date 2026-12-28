import Base
import ../evm/asset.bend as Asset

type Snapshot is Data:
  At{asset: Asset.Asset, owner: String, block: String}

def current(saved: Snapshot, account: Snapshot) -> Bool:
  At{a,o,b} = saved
  At{x,p,t} = account
  Asset.same(a,x) && (String.eq(o,p) && String.eq(b,t))

def calldata(owner: String, spender: String) -> String:
  "0xdd62ed3e000000000000000000000000" ++ (owner ++ ("000000000000000000000000" ++ spender))

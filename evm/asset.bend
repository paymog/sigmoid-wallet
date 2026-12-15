import Base

type Asset is Data:
  Contract{domain: String, genesis: String, address: String}

def same(a: Asset, b: Asset) -> Bool:
  Contract{d, g, c} = a
  Contract{e, h, k} = b
  String.eq(d, e) && (String.eq(g, h) && String.eq(c, k))

import Base

def swap(+c: Char) -> Char:
  Bool.pick(Char, Char.is_eq(c, ':'), '-', Bool.pick(Char, Char.is_eq(c, '-'), ':', c))

def encode(s: String) -> String:
  match s:
    case SNil{}:
      ""
    case SCon{c, rest}:
      SCon{swap(c), encode(rest)}

def group(+net: String) -> String:
  Bool.pick(String, String.starts_with(net, "sol:"), "sol:",
    Bool.pick(String, String.eq(net, "btc:signet") || String.eq(net, "btc:regtest"), "btc:testnet", net))

def conflict(xs: List<&2, String>, +net: String) -> Maybe<&2, String>:
  match xs:
    case Nil{}:
      None{}
    case +x <> rest:
      Bool.pick(Unit -> Maybe<&2, String>, String.eq(group(x), group(net)) && Bool.not(String.eq(x, net)),
        _ => Some{x}, _ => conflict(rest, net))(Unit{})

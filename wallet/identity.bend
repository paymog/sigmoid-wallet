import Base

type Plan is Data:
  Plan{chain: String, network: String, address: String, name: String, payload: String}

def field(value: String, rest: String) -> String:
  match value:
    case SNil{}:
      SCon{';', rest}
    case SCon{c, tail}:
      SCon{'+', SCon{c, field(tail, rest)}}

def text(plan: Plan) -> String:
  Plan{chain, network, address, name, payload} = plan
  "sigmoid:1:" ++ field(chain, field(network, field(address, field(name, payload))))

def accepts(version: String, expected: String, saved: String) -> Bool:
  String.eq(version, "1") && String.eq(expected, saved)

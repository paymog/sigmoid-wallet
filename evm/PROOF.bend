import Base
import ./LAWS.bend as Laws
import ./wire.bend as Wire
import ./intent.bend as Intent
import ./parse-proof.bend as P
import ./frame-proof.bend as Framing
import ./transfer-proof.bend as Transfer
import ./encode.bend as Encode
import ./review.bend as Review

def append_size(+xs: Wire.Octets, +ys: Wire.Octets) -> {Laws.size(xs, ys) == List.length(&2, Nat, List.append(&2, Nat, xs, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, t}:
      %append_size(t, ys) : {1n+Laws.size(t, ys) == 1n+_ : Nat}
      {==}

def take_zero(+xs: Wire.Octets) -> {List.take(&2, Nat, xs, 0n) == [] : Wire.Octets}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def take_append(+xs: Wire.Octets, +ys: Wire.Octets) -> {List.take(&2, Nat, List.append(&2, Nat, xs, ys), List.length(&2, Nat, xs)) == xs : Wire.Octets}:
  match xs:
    case Nil{}:
      take_zero(ys)
    case Con{h, t}:
      +prefix = List.take(&2, Nat, List.append(&2, Nat, t, ys), List.length(&2, Nat, t))
      %take_append(t, ys) : {(h <> prefix) == (h <> _) : Wire.Octets}
      {==}

def drop_zero(+xs: Wire.Octets) -> {List.drop(&2, Nat, xs, 0n) == xs : Wire.Octets}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def drop_append(+xs: Wire.Octets, +ys: Wire.Octets) -> {List.drop(&2, Nat, List.append(&2, Nat, xs, ys), List.length(&2, Nat, xs)) == ys : Wire.Octets}:
  match xs:
    case Nil{}:
      drop_zero(ys)
    case Con{_, t}:
      drop_append(t, ys)

def split_frame(+framing: Wire.Octets, +payload: Wire.Octets, +sig: Wire.Octets) ->
  {Laws.observe(List.length(&2, Nat, framing), List.length(&2, Nat, payload), List.append(&2, Nat, framing, List.append(&2, Nat, payload, sig))) == (framing, (payload, sig)) : Wire.Octets & (Wire.Octets & Wire.Octets)}:
  +tail = List.append(&2, Nat, payload, sig)
  +raw = List.append(&2, Nat, framing, tail)
  +width = List.length(&2, Nat, framing)
  +body = List.drop(&2, Nat, raw, width)
  +n = List.length(&2, Nat, payload)
  %Equal.sym(Wire.Octets, List.take(&2, Nat, raw, width), framing, take_append(framing, tail)) :
    {(_, (List.take(&2, Nat, body, n), List.drop(&2, Nat, body, n))) == (framing, (payload, sig)) : Wire.Octets & (Wire.Octets & Wire.Octets)}
  %Equal.sym(Wire.Octets, body, tail, drop_append(framing, tail)) :
    {(framing, (List.take(&2, Nat, _, n), List.drop(&2, Nat, _, n))) == (framing, (payload, sig)) : Wire.Octets & (Wire.Octets & Wire.Octets)}
  %take_append(payload, sig) : {(framing, (List.take(&2, Nat, tail, n), List.drop(&2, Nat, tail, n))) == (framing, (_, sig)) : Wire.Octets & (Wire.Octets & Wire.Octets)}
  %drop_append(payload, sig) : {(framing, (List.take(&2, Nat, tail, n), List.drop(&2, Nat, tail, n))) == (framing, (List.take(&2, Nat, tail, n), _)) : Wire.Octets & (Wire.Octets & Wire.Octets)}
  {==}

def frame(+short: Bool, +n: Nat, +payload: Wire.Octets, +sig: Wire.Octets) ->
  {Laws.observe(List.length(&2, Nat, Laws.header(short, n)), List.length(&2, Nat, payload), Wire.list_packet(short, n, List.append(&2, Nat, payload, sig))) == (Laws.header(short, n), (payload, sig)) : Wire.Octets & (Wire.Octets & Wire.Octets)}:
  match short:
    case True{}:
      split_frame([2n, 192n+n], payload, sig)
    case False{}:
      split_frame([2n, 248n, n], payload, sig)

def signed_prefix(+payload: Wire.Octets, +sig: Wire.Octets) ->
  {Laws.observe(List.length(&2, Nat, Laws.header(Nat.is_lt(Laws.size(payload, sig), 56n), Laws.size(payload, sig))), List.length(&2, Nat, payload), Wire.signed_packet(payload, sig)) == (Laws.header(Nat.is_lt(Laws.size(payload, sig), 56n), Laws.size(payload, sig)), (payload, sig)) : Wire.Octets & (Wire.Octets & Wire.Octets)}:
  +n = Laws.size(payload, sig)
  +header = Laws.header(Nat.is_lt(n, 56n), n)
  %append_size(payload, sig) :
    {Laws.observe(List.length(&2, Nat, header), List.length(&2, Nat, payload), Wire.list_packet(Nat.is_lt(_, 56n), _, List.append(&2, Nat, payload, sig))) == (header, (payload, sig)) : Wire.Octets & (Wire.Octets & Wire.Octets)}
  frame(Nat.is_lt(n, 56n), n, payload, sig)

def Laws.adds_signature(payload, sig, fits):
  signed_prefix(payload, sig)

def scope_matches(+raw: Wire.Octets, +payload: Wire.Octets, +network: Intent.Network, t: Intent.Transfer) -> {Review.scope(Intent.Plan{raw, payload, network, t}) == Laws.expected_scope(network) : String}:
  match network:
    case Intent.Ethereum{}:
      {==}
    case Intent.Sepolia{}:
      {==}
    case Intent.HyperEVM{}:
      {==}
    case Intent.HyperEVMMainnet{}:
      {==}
    case Intent.BaseMainnet{}:
      {==}
    case Intent.BaseSepolia{}:
      {==}

def chain_matches(+network: Intent.Network) -> {Intent.chain(network) == Laws.expected_chain(network) : Wire.Octets}:
  match network:
    case Intent.Ethereum{}:
      {==}
    case Intent.Sepolia{}:
      {==}
    case Intent.HyperEVM{}:
      {==}
    case Intent.HyperEVMMainnet{}:
      {==}
    case Intent.BaseMainnet{}:
      {==}
    case Intent.BaseSepolia{}:
      {==}

def displayed(+raw: Wire.Octets, +payload: Wire.Octets, +network: Intent.Network, -hex: Wire.Octets -> String, +t: Intent.Transfer) -> {Review.lines(hex, Intent.Plan{raw, payload, network, t}) == Laws.expected_lines(hex, network, t) : List<&2, String>}:
  match network t:
    case Intent.Ethereum{} Intent.Transfer{_, _, _, _, _, _, _}:
      {==}
    case Intent.Sepolia{} Intent.Transfer{_, _, _, _, _, _, _}:
      {==}
    case Intent.HyperEVM{} Intent.Transfer{_, _, _, _, _, _, _}:
      {==}
    case Intent.HyperEVMMainnet{} Intent.Transfer{_, _, _, _, _, _, _}:
      {==}
    case Intent.BaseMainnet{} Intent.Transfer{_, _, _, _, _, _, _}:
      {==}
    case Intent.BaseSepolia{} Intent.Transfer{_, _, _, _, _, _, _}:
      {==}

law native_payment:
  for +network: Intent.Network
  for +nonce: Wire.Octets
  for +priority: Wire.Octets
  for +maximum: Wire.Octets
  for +gas: Wire.Octets
  for +recipient: Wire.Octets
  for +amount: Wire.Octets
  for -hex: Wire.Octets -> String
  {Intent.preimage(Encode.native(network, nonce, priority, maximum, gas, recipient, amount)) ==
    Wire.packet(Encode.fields(Intent.Transfer{Laws.expected_chain(network), nonce, priority, maximum, gas, recipient, amount})) : Wire.Octets} &
  {Review.scope(Encode.native(network, nonce, priority, maximum, gas, recipient, amount)) == Laws.expected_scope(network) : String} &
  {Review.lines(hex, Encode.native(network, nonce, priority, maximum, gas, recipient, amount)) ==
    Laws.expected_lines(hex, network, Intent.Transfer{Intent.chain(network), nonce, priority, maximum, gas, recipient, amount}) : List<&2, String>}

def native_payment(network, nonce, priority, maximum, gas, recipient, amount, hex):
  +t : Intent.Transfer = Intent.Transfer{Intent.chain(network), nonce, priority, maximum, gas, recipient, amount}
  +payload = Encode.fields(t)
  +raw = Wire.packet(payload)
  wire : {raw == Wire.packet(Encode.fields(Intent.Transfer{Laws.expected_chain(network), nonce, priority, maximum, gas, recipient, amount})) : Wire.Octets} =
    (%chain_matches(network) : {raw == Wire.packet(Encode.fields(Intent.Transfer{_, nonce, priority, maximum, gas, recipient, amount})) : Wire.Octets}; {==})
  (wire, (scope_matches(raw, payload, network, t), displayed(raw, payload, network, hex, t)))

def agreement(+raw: Wire.Octets, +payload: Wire.Octets, +signature: Wire.Octets, +network: Intent.Network, -hex: Wire.Octets -> String, +t: Intent.Transfer, framed: Framing.Framed(raw, payload), decoded: Transfer.Decoded(payload, network, t)) -> Laws.agreement(raw, network, signature, hex, Intent.Plan{raw, payload, network, t}):
  (+encoded, chain) = decoded
  +fields = Encode.fields(t)
  exact : {Wire.packet(fields) == raw : Wire.Octets} = (%Equal.sym(Wire.Octets, fields, payload, encoded) : {Wire.packet(_) == raw : Wire.Octets}; framed)
  %encoded : Laws.agreement(raw, network, signature, hex, Intent.Plan{raw, _, network, t})
  (Equal.trans(Wire.Octets, Transfer.chain_id(t), Intent.chain(network), Laws.expected_chain(network), chain, chain_matches(network)), (scope_matches(raw, fields, network, t), (displayed(raw, fields, network, hex, t), ({==}, (exact, signed_prefix(fields, signature))))))

def prepared_body(+raw: Wire.Octets, +network: Intent.Network, +signature: Wire.Octets, -hex: Wire.Octets -> String, +payload: Wire.Octets, framed: Framing.Framed(raw, payload)) -> Laws.accepted(raw, network, signature, hex, Result.bind(&2, &2, String, Intent.Transfer, Intent.Plan, Intent.decode(payload, network), t => Done{Intent.Plan{raw, payload, network, t}})):
  P.bind(Intent.Transfer, Intent.Plan, t => Transfer.Decoded(payload, network, t), plan => Laws.agreement(raw, network, signature, hex, plan), Intent.decode(payload, network), t => Done{Intent.Plan{raw, payload, network, t}}, Transfer.decode(payload, network), +t => decoded => agreement(raw, payload, signature, network, hex, t, framed, decoded))

def Laws.review_matches_preimage(raw, network, signature, hex):
  P.bind(Intent.Octets, Intent.Plan, payload => Framing.Framed(raw, payload), plan => Laws.agreement(raw, network, signature, hex, plan), Intent.body(raw), payload => Intent.prepare_body(raw, payload, network), Framing.body(raw), +payload => framed => prepared_body(raw, network, signature, hex, payload, framed))

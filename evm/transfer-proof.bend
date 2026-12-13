import Base
import ./intent.bend as Intent
import ./wire.bend as Wire
import ./parse-proof.bend as P
import ./field-proof.bend as F

def int_then(n: Intent.Octets, suffix: Intent.Octets) -> Intent.Octets:
  List.append(&2, Nat, Wire.scalar(n), suffix)

def addr_then(addr: Intent.Octets, suffix: Intent.Octets) -> Intent.Octets:
  148n <> List.append(&2, Nat, addr, suffix)

# EIP-1559 unsigned field order, specialized to the native-transfer domain.
def fields(t: Intent.Transfer) -> Intent.Octets:
  Intent.Transfer{id, nonce, tip, cap, gas, to, value} = t
  int_then(id, int_then(nonce, int_then(tip, int_then(cap, int_then(gas, addr_then(to, int_then(value, [128n, 192n])))))))

def chain_id(t: Intent.Transfer) -> Intent.Octets:
  Intent.Transfer{id, _, _, _, _, _, _} = t
  id

def Decoded(+payload: Intent.Octets, +network: Intent.Network, +t: Intent.Transfer) -> Type:
  {fields(t) == payload : Intent.Octets} & {chain_id(t) == Intent.chain(network) : Intent.Octets}

def read_integer(+xs: Intent.Octets, +w: Nat, -Q: Intent.Transfer -> Type, -next: Intent.Field -> Intent.Parse(Intent.Transfer), prove: @+f:Intent.Field -> F.IntField(xs, f) -> P.OnDone(Intent.Transfer, next(f), Q)) -> P.OnDone(Intent.Transfer, Result.bind(&2, &2, String, Intent.Field, Intent.Transfer, Intent.integer(xs, w), next), Q):
  P.bind(Intent.Field, Intent.Transfer, f => F.IntField(xs, f), Q, Intent.integer(xs, w), next, F.integer(xs, w), prove)

def read_address(+xs: Intent.Octets, -Q: Intent.Transfer -> Type, -next: Intent.Field -> Intent.Parse(Intent.Transfer), prove: @+f:Intent.Field -> F.AddressField(xs, f) -> P.OnDone(Intent.Transfer, next(f), Q)) -> P.OnDone(Intent.Transfer, Result.bind(&2, &2, String, Intent.Field, Intent.Transfer, Intent.address(xs), next), Q):
  P.bind(Intent.Field, Intent.Transfer, f => F.AddressField(xs, f), Q, Intent.address(xs), next, F.address(xs), prove)

def assemble(+payload: Intent.Octets, +id: Intent.Field, +nonce: Intent.Field, +tip: Intent.Field, +cap: Intent.Field, +gas: Intent.Field, +addr: Intent.Field, +amount: Intent.Field, e1: F.IntField(payload, id), e2: F.IntField(Intent.rest(id), nonce), e3: F.IntField(Intent.rest(nonce), tip), e4: F.IntField(Intent.rest(tip), cap), e5: F.IntField(Intent.rest(cap), gas), e6: F.AddressField(Intent.rest(gas), addr), e7: F.IntField(Intent.rest(addr), amount), e8: {[128n, 192n] == Intent.rest(amount) : Intent.Octets}) -> {fields(Intent.Transfer{Intent.bytes(id), Intent.bytes(nonce), Intent.bytes(tip), Intent.bytes(cap), Intent.bytes(gas), Intent.bytes(addr), Intent.bytes(amount)}) == payload : Intent.Octets}:
  +c = Intent.bytes(id)
  +n = Intent.bytes(nonce)
  +p = Intent.bytes(tip)
  +m = Intent.bytes(cap)
  +g = Intent.bytes(gas)
  +a = Intent.bytes(addr)
  +v = Intent.bytes(amount)
  +out = fields(Intent.Transfer{c, n, p, m, g, a, v})
  %e1 : {out == _ : Intent.Octets}
  %e2 : {out == int_then(c, _) : Intent.Octets}
  %e3 : {out == int_then(c, int_then(n, _)) : Intent.Octets}
  %e4 : {out == int_then(c, int_then(n, int_then(p, _))) : Intent.Octets}
  %e5 : {out == int_then(c, int_then(n, int_then(p, int_then(m, _)))) : Intent.Octets}
  %e6 : {out == int_then(c, int_then(n, int_then(p, int_then(m, int_then(g, _))))) : Intent.Octets}
  %e7 : {out == int_then(c, int_then(n, int_then(p, int_then(m, int_then(g, addr_then(a, _)))))) : Intent.Octets}
  %e8 : {out == int_then(c, int_then(n, int_then(p, int_then(m, int_then(g, addr_then(a, int_then(v, _))))))) : Intent.Octets}
  {==}

def decode(+payload: Intent.Octets, +network: Intent.Network) -> P.OnDone(Intent.Transfer, Intent.decode(payload, network), t => Decoded(payload, network, t)):
  -motive : Intent.Transfer -> Type = t => Decoded(payload, network, t)
  read_integer(payload, 32n, motive, f => Intent.after_chain(network, f), +id => e1 =>
    (+c = Intent.bytes(id);
     +xs = Intent.rest(id);
     P.guarded(Intent.Transfer, motive, Intent.equal_bytes(c, Intent.chain(network)), "Transaction chain ID does not match the network", Result.bind(&2, &2, String, Intent.Field, Intent.Transfer, Intent.integer(xs, 8n), f => Intent.after_nonce(c, f)), h =>
       read_integer(xs, 8n, motive, f => Intent.after_nonce(c, f), +nonce => e2 =>
         (+n = Intent.bytes(nonce);
          +xs = Intent.rest(nonce);
          P.guarded(Intent.Transfer, motive, Intent.ordered(n, [255n, 255n, 255n, 255n, 255n, 255n, 255n, 254n]), "Nonce exceeds EIP-2681 limit", Result.bind(&2, &2, String, Intent.Field, Intent.Transfer, Intent.integer(xs, 32n), f => Intent.after_tip(c, n, f)), _ =>
            read_integer(xs, 32n, motive, f => Intent.after_tip(c, n, f), +tip => e3 =>
              (+p = Intent.bytes(tip);
               +xs = Intent.rest(tip);
               read_integer(xs, 32n, motive, f => Intent.after_cap(c, n, p, f), +cap => e4 =>
                 (+m = Intent.bytes(cap);
                  +xs = Intent.rest(cap);
                  P.guarded(Intent.Transfer, motive, Intent.ordered(p, m), "Priority fee exceeds max fee", Result.bind(&2, &2, String, Intent.Field, Intent.Transfer, Intent.integer(xs, 8n), f => Intent.after_gas(c, n, p, m, f)), _ =>
                    read_integer(xs, 8n, motive, f => Intent.after_gas(c, n, p, m, f), +gas => e5 =>
                      (+g = Intent.bytes(gas);
                       +xs = Intent.rest(gas);
                       P.guarded(Intent.Transfer, motive, Intent.ordered([82n, 8n], g), "Gas limit is below intrinsic cost", Result.bind(&2, &2, String, Intent.Field, Intent.Transfer, Intent.address(xs), f => Intent.after_address(c, n, p, m, g, f)), _ =>
                         read_address(xs, motive, f => Intent.after_address(c, n, p, m, g, f), +addr => e6 =>
                           (+a = Intent.bytes(addr);
                            +xs = Intent.rest(addr);
                            read_integer(xs, 32n, motive, f => Intent.after_value(c, n, p, m, g, a, f), +amount => e7 =>
                              (+xs = Intent.rest(amount);
                               P.bind(Unit, Intent.Transfer, _ => {[128n, 192n] == xs : Intent.Octets}, motive, Intent.native_only(xs), _ => Done{Intent.Transfer{c, n, p, m, g, a, Intent.bytes(amount)}}, F.native_only(xs), _ => e8 =>
                                 (assemble(payload, id, nonce, tip, cap, gas, addr, amount, e1, e2, e3, e4, e5, e6, e7, e8), F.equal_bytes(c, Intent.chain(network), h)))))))))))))))))))))

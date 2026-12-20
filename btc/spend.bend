import Base
import ./intent.bend as I
import ./address.bend as Address
import ../address.bend as A
import ./policy.bend as P
import ../bitcoin/address.bend as Addr
import ../bitcoin/tx.bend as Tx
import ../spend/facts.bend as F
import ../spend/rules.bend as R
import ../spend/decision.bend as G
import bend-kit-int@0.2.0.0/int.bend as Int

def Octets() -> Data: List<&2, Nat>
def Checksums() -> Data: List<&2, Octets>
def Payments() -> Data: List<&2, F.Payment>

type Derived is Data:
  External{}
  Single{claimed: Octets, key: Octets, script: Octets}
  Multi{branch: Nat, script: Octets}

def Keys() -> Data: List<&2, Derived>

def owns(raw: Octets, key: Derived) -> Bool:
  match key:
    case External{}: False{}
    case Single{claimed, pub, script}: Addr.same(claimed, pub) && Addr.same(raw, script)
    case Multi{branch, script}: Nat.is_eq(branch, 1n) && Addr.same(raw, script)

def network(net: Addr.Network) -> String:
  match net:
    case Addr.Main{}: "btc:mainnet"
    case Addr.Test{}: "btc:testnet"
    case Addr.Signet{}: "btc:signet"
    case Addr.Regtest{}: "btc:regtest"

def address(net: Addr.Network, dst: Addr.Script, checksum: Octets) -> Maybe<&2, String>:
  match dst:
    case Addr.P2PKH{hash}: Address.p2pkh(net, hash, checksum)
    case Addr.P2WPKH{+hash}: Address.witness(net, 0n, hash, Addr.P2WPKH{hash})
    case Addr.P2TR{+key}: Address.witness(net, 1n, key, Addr.P2TR{key})

def witness(+net: Addr.Network, +program: Octets) -> Maybe<&2, String>:
  +text = Addr.segwit.encode(net, 0n, program)
  A.verified(0n <> 32n <> program, text, Address.witness.decode(net, text))


def render.row(row: Maybe<&2, I.Row>, wsh: Bool, raw: Octets, net: Addr.Network, checksum: Octets) -> Maybe<&2, String>:
  match row wsh raw:
    case Some{I.Row{dst, _}} _ _: address(net, dst, checksum)
    case None{} True{} Con{0n, Con{32n, +program}}:
      Bool.pick(Maybe<&2, String>, Nat.is_eq(Tx.len(program), 32n),
        witness(net, program), None{})
    case _ _ _: None{}

def render(net: Addr.Network, wsh: Bool, +out: Tx.TxOut, checksum: Octets) -> Maybe<&2, String>:
  Tx.TxOut{_, raw} = out
  render.row(I.row(out), wsh, raw, net, checksum)

def pay(change: Bool, value: Tx.Sats, id: String, rest: Payments) -> Payments:
  match change:
    case True{}: rest
    case False{}: F.Payment{id, P.units(I.amount(value))} <> rest

def payments(+net: Addr.Network, +wsh: Bool, outs: List<&2, Tx.TxOut>, sums: Checksums, keys: Keys) -> Maybe<&2, Payments>:
  match outs sums keys:
    case Nil{} Nil{} Nil{}: Some{[]}
    case Con{Tx.TxOut{+v, +raw}, os} Con{sum, ss} Con{k, ks}:
      do Maybe<&2, Payments>:
        id : String <- render(net, wsh, Tx.TxOut{v, raw}, sum)
        rest : Payments <- payments(net, wsh, os, ss, ks)
        return pay(owns(raw, k), v, id, rest)
    case _ _ _: None{}

def verified(ins: List<&2, Tx.TxIn>, prevs: List<&2, Tx.TxOut>, flags: List<&2, Bool>) -> Bool:
  match ins prevs flags:
    case Nil{} Nil{} Nil{}: True{}
    case Con{_, xs} Con{_, ys} Con{True{}, zs}: verified(xs, ys, zs)
    case _ _ _: False{}

def cost(a: Maybe<&2, Int.U64>, b: Maybe<&2, Int.U64>) -> Maybe<&2, Int.U64>:
  match a b:
    case Some{x} Some{y}: I.fee(x, y)
    case _ _: None{}

def assemble(verified: Bool, fee: Maybe<&2, Int.U64>, xs: Maybe<&2, Payments>, ins: List<&2, Tx.TxIn>, +name: String, signer: String, own: String) -> Maybe<&2, G.Evidence>:
  match verified fee xs:
    case True{} Some{cost} Some{ps}: Some{G.Evidence{F.Facts{name, signer, R.Transfer{}, name, ps, P.units(cost)}, own, P.points(ins)}}
    case _ _ _: None{}

def evidence(+ins: List<&2, Tx.TxIn>, +os: List<&2, Tx.TxOut>, +prevs: List<&2, Tx.TxOut>, full: List<&2, Bool>, +net: Addr.Network, wsh: Bool, sums: Checksums, keys: Keys, signer: String, own: String) -> Maybe<&2, G.Evidence>:
  assemble(verified(ins, prevs, full), cost(I.total(prevs), I.total(os)), payments(net, wsh, os, sums, keys), ins, network(net), signer, own)

type Decision is Data:
  Decision{reviewed: I.Reviewed, evidence: Maybe<&2, G.Evidence>}

def decide(+reviewed: I.Reviewed, net: Addr.Network, wsh: Bool, sums: Checksums, keys: Keys, signer: String, own: String) -> Decision:
  I.Reviewed{I.Plan{Tx.Tx{_, ins, os, _}, prevs}, full} = reviewed
  Decision{reviewed, evidence(ins, os, prevs, full, net, wsh, sums, keys, signer, own)}

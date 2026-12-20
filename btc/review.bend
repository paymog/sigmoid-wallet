import Base
import ../amount-word.bend as Amount
import ../input.bend as Input
import ./intent.bend as Intent
import ../bitcoin/bitcoin.bend as Btc
import ../bitcoin/address.bend as Addr
import ./spend.bend as Spend
import ./funding.bend as Funding
import ../bitcoin/psbt.bend as P
import ../bitcoin/tx.bend as Tx
import bend-kit-int@0.2.0.0/int.bend as Int

def parent(full: Maybe<&2, Tx.Tx>, w: Maybe<&2, Tx.TxOut>) -> IO(Funding.Parent):
  match full:
    case None{}: IO.pure(Funding.Parent, Funding.Witness{w})
    case Some{+tx}:
      do IO<Funding.Parent>:
        r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Btc.txid(tx)
        hash : Spend.Octets <- IO.pass(Spend.Octets, Btc.digest.octets(r))
        return Funding.Full{hash, tx, w}

def parents(maps: List<&2, List<&2, P.Entry>>) -> IO(Funding.Parents):
  match maps:
    case Nil{}: IO.pure(Funding.Parents, [])
    case Con{+m, rest}:
      do IO<Funding.Parents>:
        head : Funding.Parent <- parent(P.in.non_witness_utxo(m), P.in.witness_utxo(m))
        tail : Funding.Parents <- parents(rest)
        return head <> tail

def checked(result: Funding.Checked) -> IO(Funding.Funding):
  match result:
    case Fail{error}: IO.die(Funding.Funding, 1, error)
    case Done{funding}: IO.pure(Funding.Funding, funding)

def fee.verified(flags: List<&2, Bool>) -> Bool:
  match flags:
    case Nil{}:
      True{}
    case Con{full, rest}:
      full && fee.verified(rest)

def checksum(net: Addr.Network, row: Maybe<&2, Intent.Row>) -> IO(Spend.Octets):
  match row:
    case Some{Intent.Row{Addr.P2PKH{hash}, _}}:
      do IO<Spend.Octets>:
        sum : Result<&1, &1, U32 & String, Spend.Octets> <- Btc.checksum(Addr.p2pkh.prefix(net) <> hash)
        IO.pass(Spend.Octets, sum)
    case _: IO.pure(Spend.Octets, [])

def display(outputs: List<&2, Tx.TxOut>, +net: Addr.Network, +wsh: Bool) -> IO(Spend.Checksums):
  match outputs:
    case Nil{}: IO.pure(Spend.Checksums, [])
    case Con{+out, rest}:
      Tx.TxOut{value, _} = out
      +row = Intent.row(out)
      error = Bool.pick(String, Maybe.is_some(&2, Intent.Row, row), "Bitcoin recipient address did not round trip", "Unsupported output script")
      do IO<Spend.Checksums>:
        +sum : Spend.Octets <- checksum(net, row)
        address : String <- Input.require(String, Spend.render(net, wsh, out, sum), error)
        IO.print_err(Intent.output.line(address, value))
        tail : Spend.Checksums <- display(rest, net, wsh)
        return sum <> tail

def fee.label(net: Addr.Network, flags: List<&2, Bool>) -> String:
  match net:
    case Addr.Main{}:
      "Fee (verified against previous transactions): "
    case _:
      Bool.pick(String, fee.verified(flags), "Fee (from PSBT): ", "Fee estimate (unverified witness-only UTXO data): ")

def review.notice(net: Addr.Network) -> IO(Unit):
  match net:
    case Addr.Main{}:
      IO.print_err("Bitcoin mainnet: check every output. Change is not identified.")
    case _:
      IO.pure(Unit, Unit{})

type Details is Data:
  Details{reviewed: Intent.Reviewed, checksums: Spend.Checksums, wsh: Bool}

def finish(tx: Tx.Tx, +net: Addr.Network, checked: Funding.Funding, +wsh: Bool) -> IO(Details):
  Funding.Funding{prevs, +flags} = checked
  do IO<Details>:
    +plan : Intent.Plan = Intent.Plan{tx, prevs}
    paid : Int.U64 <- Input.require(Int.U64, Intent.total(Intent.spent(plan)), "Amount out of range")
    sent : Int.U64 <- Input.require(Int.U64, Intent.total(Intent.outputs(plan)), "Amount out of range")
    +fee : Int.U64 <- Input.require(Int.U64, Intent.fee(paid, sent), "Outputs exceed inputs")
    review.notice(net)
    sums : Spend.Checksums <- display(Intent.outputs(plan), net, wsh)
    IO.print_err(fee.label(net, flags) ++ Amount.show(fee) ++ " sat")
    return Details{Intent.Reviewed{plan, flags}, sums, wsh}

def mainnet(net: Addr.Network) -> Bool:
  match net:
    case Addr.Main{}:
      True{}
    case _:
      False{}

def review(+p: P.Psbt, +tx: Tx.Tx, +net: Addr.Network, wsh: Bool) -> IO(Details):
  P.Psbt{_, maps, _} = p
  Tx.Tx{_, ins, +outs, _} = tx
  do IO<Details>:
    Input.check(Bool.not(mainnet(net)) || P.v0.only(p), "Mainnet PSBT v0 must not contain PSBT v2 transaction fields")
    Input.check(Nat.is_lt(0n, Tx.count(Tx.TxOut, outs)), "Transaction has no outputs")
    ps : Funding.Parents <- parents(maps)
    checked : Funding.Funding <- checked(Funding.collect(ins, ps, Set.new(), mainnet(net)))
    finish(tx, net, checked, wsh)

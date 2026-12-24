import Base
import ./identity.bend as I
import ./plan.bend as Plan
import ./result.bend as R
import ./evidence.bend as E
import ./keypath.bend as K
import ./payment.bend as Payment
import ../btc/intent.bend as Intent
import ../btc/funding.bend as Funding
import ../btc/spend.bend as Spend
import ../bitcoin/bip32.bend as Bip
import ../bitcoin/psbt.bend as P
import ../bitcoin/tx.bend as Tx
import ../bitcoin/address.bend as Addr
import ../decoding.bend as D
import bend-kit-crypto@0.2.3.0/crypto.bend as Crypto
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-kit-int@0.2.0.0/int.bend as Int

def required(-X: Data, value: Maybe<&2, X>, error: String) -> IO(X):
  match value:
    case Some{x}: IO.pure(X, x)
    case None{}: R.fail(X, "review", "storage", error)

def native(scale: String) -> String:
  "{\"kind\":\"native\",\"id\":null,\"name\":null,\"decimals\":" ++ scale ++ "}"

def output(to: String, change: Bool, asset: String, amount: String) -> String:
  "{\"to\":" ++ R.quote(to) ++ ",\"role\":\"" ++ Bool.pick(String, change, "change", "recipient") ++ "\",\"asset\":" ++ asset ++ ",\"amount\":" ++ R.quote(amount) ++ "}"

def check(label: String, basis: String, result: String) -> String:
  ",{\"name\":" ++ R.quote(label) ++ ",\"basis\":\"" ++ basis ++ "\",\"result\":\"" ++ result ++ "\"}"

def wallet(label: String, ok: Bool) -> String:
  check(label, "wallet", Bool.pick(String, ok, "pass", "fail"))

def signed(label: String) -> String:
  check(label, "signed", "pass")

def details(rows: String, kind: String, amount: String, cap: String, checks: String) -> String:
  ",\"outputs\":[" ++ rows ++ "],\"fee\":{\"kind\":\"" ++ kind ++ "\",\"amount\":" ++ R.quote(amount) ++ ",\"cap\":" ++ cap ++ "},\"checks\":[" ++ String.drop(signed("Recipients and amounts") ++ checks, 1n)

def digest(bytes: Bytes.Bytes) -> IO(D.Octets):
  Bytes.Bytes{n, a} = bytes
  do IO<D.Octets>:
    pair : U32 & Array<U32> <- R.sql(U32 & Array<U32>, "review", Crypto.sha256.words(n, a))
    return Tx.of_bytes(Plan.pack(pair))

def hash(bytes: D.Octets) -> IO(D.Octets):
  do IO<D.Octets>:
    first : D.Octets <- digest(Tx.to_bytes(bytes))
    digest(Tx.to_bytes(first))

def parent(full: Maybe<&2, Tx.Tx>, witness: Maybe<&2, Tx.TxOut>) -> IO(Funding.Parent):
  match full:
    case None{}: IO.pure(Funding.Parent, Funding.Witness{witness})
    case Some{+tx}:
      do IO<Funding.Parent>:
        id : D.Octets <- hash(Tx.serialize.legacy(tx))
        return Funding.Full{id, tx, witness}

def parents(maps: List<&2, List<&2, P.Entry>>) -> IO(Funding.Parents):
  match maps:
    case Nil{}: IO.pure(Funding.Parents, [])
    case Con{+m, rest}:
      do IO<Funding.Parents>:
        p : Funding.Parent <- parent(P.in.non_witness_utxo(m), P.in.witness_utxo(m))
        tail : Funding.Parents <- parents(rest)
        return p <> tail

def fee(result: Funding.Checked, outs: List<&2, Tx.TxOut>) -> IO(Int.U64):
  match result:
    case Fail{error}: R.fail(Int.U64, "review", "storage", error)
    case Done{Funding.Funding{prev, _}}:
      required(Int.U64, Spend.cost(Intent.total(prev), Intent.total(outs)), "Invalid Bitcoin fee")

def checksum(row: Maybe<&2, Intent.Row>, net: Addr.Network) -> IO(D.Octets):
  match row:
    case Some{Intent.Row{Addr.P2PKH{key}, _}}:
      do IO<D.Octets>:
        bytes : D.Octets <- hash(Addr.p2pkh.prefix(net) <> key)
        return List.take(&2, Nat, bytes, 4n)
    case _: IO.pure(D.Octets, [])

def cosigner(ds: List<&2, P.Derivation>, +fp: D.Octets, +account: D.Octets) -> Bool:
  match ds:
    case Nil{}: False{}
    case Con{P.Derivation{_, origin}, rest}:
      E.owned(fp, account, True{}, Some{origin}) || cosigner(rest, fp, account)

type Origin is Data:
  Origin{multi: Bool, fingerprint: D.Octets, account: D.Octets}

def change(origin: Origin, +m: List<&2, P.Entry>) -> Bool:
  match origin:
    case Origin{False{}, fp, account}: E.change(fp, account, m)
    case Origin{True{}, fp, account}: cosigner(P.out.bip32_derivations(m), fp, account)

def prepend(pair: String & String, row: String, recipient: String) -> String & String:
  (more, recipients) = pair
  (row ++ more, recipient ++ recipients)

def rows(outs: List<&2, Tx.TxOut>, maps: List<&2, List<&2, P.Entry>>, +net: Addr.Network, +origin: Origin, sep: String) -> IO(String & String):
  match outs maps:
    case Nil{} Nil{}: IO.pure(String & String, ("", ""))
    case Con{Tx.TxOut{+value, script}, rest} Con{m, tail}:
      Origin{+multi, fp, account} = origin
      +out : Tx.TxOut = Tx.TxOut{value, script}
      +source : Origin = Origin{multi, fp, account}
      +own = change(source, m)
      do IO<String & String>:
        sum : D.Octets <- checksum(Intent.row(out), net)
        to : String <- required(String, Spend.render(net, multi, out, sum), "Unsupported Bitcoin output")
        pair : String & String <- rows(rest, tail, net, source, ",")
        row : String = output(to, own, native("8"), Int.U64.show(Intent.amount(value)))
        return prepend(pair, sep ++ row, Bool.pick(String, own, "", D.hex_encode(Tx.txout(out))))
    case _ _: R.fail(String & String, "review", "storage", "Missing output information")

def finish(pair: String & String, saved: String, +cost: Int.U64, cap: String, limit: Int.U64) -> String:
  (outputs, recipients) = pair
  checks = wallet("Recipients match the saved payment", String.eq(recipients, saved)) ++ wallet("Fee is within the saved cap", Int.U64.is_le(cost, limit)) ++ check("Change ownership needs an independent check", "wallet", "unknown")
  details(outputs, "exact", Int.U64.show(cost), R.quote(cap), checks)

def transaction(+db: U32, +id: String, path: String, +network: String, p: P.Psbt, tx: Tx.Tx) -> IO(String):
  P.Psbt{_, inputs, maps} = p
  Tx.Tx{_, ins, +outs, _} = tx
  +main = String.eq(network, "mainnet")
  net = Bool.pick(Addr.Network, main, Addr.Main{}, Bool.pick(Addr.Network, String.eq(network, "signet"), Addr.Signet{}, Addr.Regtest{}))
  do IO<String>:
    R.require(Nat.is_lt(0n, Tx.count(Tx.TxOut, outs)), "review", "storage", "No Bitcoin outputs")
    ps : Funding.Parents <- parents(inputs)
    +cost : Int.U64 <- fee(Funding.collect(ins, ps, Set.new(), main), outs)
    +cap : String <- R.scalar(db, "review", "SELECT cap FROM plans WHERE id=?", [id])
    limit : Int.U64 <- required(Int.U64, Payment.sats(cap), "Invalid saved fee cap")
    saved : String <- R.scalar(db, "review", "SELECT recipients FROM plans WHERE id=?", [id])
    +source : String <- R.scalar(db, "review", "SELECT substr(change,instr(change,'[')+1,instr(change,']')-instr(change,'[')-1) FROM plans JOIN descriptors USING(name) WHERE id=?", [id])
    fp : D.Octets <- required(D.Octets, D.hex(String.take(source, 8n)), "Invalid Bitcoin fingerprint")
    steps : List<&2, Bip.Step> <- required(List<&2, Bip.Step>, Bip.path.read("m" ++ String.drop(source, 8n)), "Invalid Bitcoin path")
    pair : String & String <- rows(outs, maps, net, Origin{String.starts_with(path, "m/48'"), fp, K.numbers(steps)}, "")
    return finish(pair, saved, cost, cap, limit)

def review(db: U32, plan: I.Plan, path: String) -> IO(String):
  I.Plan{_, network, _, id, text} = plan
  do IO<String>:
    +p : P.Psbt <- required(P.Psbt, P.parse.base64(text), "Invalid saved Bitcoin transaction")
    R.require(P.v0.only(p), "review", "storage", "Expected a version 0 Bitcoin payment")
    tx : Tx.Tx <- required(Tx.Tx, P.tx(p), "Missing unsigned transaction")
    transaction(db, id, path, network, p, tx)

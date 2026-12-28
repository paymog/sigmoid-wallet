import Base
import ../preimage.bend as Tree
import ./intent.bend as I
import ./amount.bend as A
import ./address.bend as Address
import ../input.bend as Input
import ../amount-word.bend as W
import ../spend/facts.bend as F
import ../spend/rules.bend as R
import bend-kit-int@0.2.0.0/int.bend as Int

def units(amount: Int.U64) -> Word(256n):
  Int.U64{lo} = amount
  W.join(64n, 192n, lo, Word.zero(192n))

def facts(+mainnet: Bool, signer: String, dest: String, amount: Int.U64) -> F.Facts:
  +net = Bool.pick(String, mainnet, "hype:mainnet", "hype:testnet")
  asset = net ++ ":spot:" ++ String.drop(I.token(mainnet), 7n)
  F.Facts{net, signer, R.Transfer{}, asset, [F.Payment{dest, units(amount)}], Word.zero(256n)}

def payment(-T: Type, parsed: Maybe<&2, Int.U64>, mainnet: Bool, signer: String, dest: String, reject: String -> T, admit: F.Facts -> T) -> T:
  match parsed:
    case None{}:
      reject(A.error())
    case Some{+amount}:
      Bool.pick(Unit -> T, Int.U64.is_zero(amount), _ => reject("HYPE amount must be positive"), _ => admit(facts(mainnet, signer, dest, amount)))(Unit{})

type Fields is Data:
  Fields{dest: String, amount: String, time: String}

def required(-T: Data, value: Maybe<&2, T>, error: String) -> Result<&2, &2, String, T>:
  match value:
    case None{}: Fail{error}
    case Some{x}: Done{x}

def field(xs: List<&2, Input.SpotField>, +name: String) -> Result<&2, &2, String, String>:
  required(String, Input.spot_field(xs, name), "Missing spotSend field: " ++ name)

def check(ok: Bool, error: String) -> Result<&2, &2, String, Unit>:
  match ok:
    case True{}: Done{Unit{}}
    case False{}: Fail{error}

def admission(+mainnet: Bool, text: String) -> Result<&2, &2, String, Fields>:
  do Result<&2, &2, String, Fields>:
    +xs : List<&2, Input.SpotField> <- required(List<&2, Input.SpotField>, Input.spot_json(text), "Invalid spotSend JSON object")
    kind : String <- field(xs, "type")
    _: Unit <- check(String.eq(kind, I.action_kind()), "Expected spotSend action")
    chain : String <- field(xs, "hyperliquidChain")
    _: Unit <- check(String.eq(chain, I.chain(mainnet)), "Expected HyperCore " ++ I.chain(mainnet) ++ " action")
    cid : String <- field(xs, "signatureChainId")
    _: Unit <- check(String.eq(cid, I.chain_id()), "Expected signatureChainId " ++ I.chain_id())
    asset : String <- field(xs, "token")
    _: Unit <- check(String.eq(asset, I.token(mainnet)), "Expected the HyperCore " ++ I.chain(mainnet) ++ " HYPE token")
    dest : String <- field(xs, "destination")
    amount : String <- field(xs, "amount")
    +time : String <- field(xs, "time")
    _: Unit <- check(A.digits(time), "Expected a positive integer timestamp in milliseconds")
    return Fields{dest, amount, time}

type Accepted is Data:
  Accepted{action: I.Action, facts: F.Facts, parts: Tree.Preimage}

def Decision() -> Data:
  Result<&2, &2, String, Accepted>

def prepared(result: Result<&1, &1, U32 & String, I.Action>, signer: String) -> Decision:
  match result:
    case Fail{(_, error)}: Fail{error}
    case Done{+a}:
      I.SpotSend{net, dest, amount, _} = a
      payment(Decision, A.decode(amount), net, signer, dest, error => Fail{error}, f => Done{Accepted{a, f, I.signing(a)}})

def parse(result: Result<&2, &2, String, Fields>, net: Bool, signer: String) -> Decision:
  match result:
    case Fail{error}: Fail{error}
    case Done{Fields{dest, amount, time}}:
      prepared(Address.prepare(net, dest, amount, time), signer)

def decide(+net: Bool, signer: String, text: String) -> Decision:
  parse(admission(net, text), net, signer)

def route(-T: Type, accepted: Accepted, gate: I.Action -> F.Facts -> (Unit -> T) -> T,
    provider: Tree.Preimage -> (String -> String -> Nat -> T) -> T, emit: String -> T) -> T:
  Accepted{+a, facts, parts} = accepted
  gate(a)(facts)(_ => I.exchange(T, a, parts, provider, emit))

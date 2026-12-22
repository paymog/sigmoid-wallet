import Base
import ./core.bend as Core
import ./gap.bend as Gap
import ./watch.bend as Watch
import ./store.bend as Store
import ../input.bend as Input
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def label(info: Maybe<&1, Json.Val>) -> IO(String):
  match info:
    case Some{Json.Arr{[]}}:
      IO.pure(String, "")
    case Some{Json.Arr{[value]}}:
      Watch.text(value)
    case _:
      IO.die(String, 1, "Invalid Core address labels")

def destination(value: Maybe<&1, Json.Val>) -> IO(String):
  match value:
    case Some{address}:
      Watch.text(address)
    case None{}:
      IO.die(String, 1, "Missing receipt address")

# Core encodes a random P2WSH program on its own network. No witness script is known.
def marker(old: String, db: U32, node: Core.Node) -> IO(String):
  match old:
    case "":
      do IO<String>:
        script : String <- Store.scalar(db, "SELECT '0020'||hex(randomblob(32))", [])
        decoded : Json.Val <- Watch.get(node, "decodescript", [Watch.string(script)])
        destination(Json.get(decoded, "address"))
    case _:
      IO.pure(String, old)

def rescan(+db: U32, +node: Core.Node, scope: String, +desc: String, +birthday: Nat, end: Nat, old: String) -> IO(Unit):
  do IO<Unit>:
    limit : Nat <- Watch.ensure(node, desc, birthday, end)
    +address : String <- marker(old, db, node)
    +token : String <- Store.scalar(db, "SELECT 'sigmoid-scan:'||hex(randomblob(32))", [])
    _ : Json.Val <- Watch.get(node, "setlabel", [Watch.string(address), Watch.string(token)])
    Store.execute(db, "INSERT OR REPLACE INTO scan_receipts VALUES(?,?,?,?,?,?)", [desc, scope, address, token, Nat.show(birthday), Nat.show(limit)])

def reuse(ok: Bool, db: U32, node: Core.Node, scope: String, desc: String, birthday: Nat, end: Nat, old: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      rescan(db, node, scope, desc, birthday, end, old)

def pruned(height: Maybe<&1, Json.Val>) -> IO(Bool):
  match height:
    case None{}:
      IO.pure(Bool, False{})
    case Some{value}:
      Watch.seen(value)

# A new import also asks Core to resubmit wallet transactions to the mempool.
def can_reuse(scanned: Nat, node: Core.Node) -> IO(Bool):
  match scanned:
    case 0n:
      do IO<Bool>:
        info : Json.Val <- Watch.get(node, "getblockchaininfo", [])
        pruned(Json.get(info, "pruneheight"))
    case 1n+k:
      IO.pure(Bool, True{})

def check(row: Maybe<&1, Json.Val>, db: U32, +node: Core.Node, scope: String, desc: String, +birthday: Nat, +end: Nat, scanned: Nat) -> IO(Unit):
  match row:
    case Some{Json.Arr{[Json.Str{addr}, Json.Str{token}, Json.Num{start}, Json.Num{high}]}}:
      +address = Bytes.to_string(addr)
      +saved = Bytes.to_string(token)
      do IO<Unit>:
        since : Nat <- Input.require(Nat, Nat.read(Bytes.to_string(start)), "Invalid scan birthday")
        limit : Nat <- Input.require(Nat, Nat.read(Bytes.to_string(high)), "Invalid scan range")
        info : Json.Val <- Watch.get(node, "getaddressinfo", [Watch.string(address)])
        +actual : String <- label(Json.get(info, "labels"))
        allowed : Bool <- can_reuse(scanned, node)
        reuse(allowed && Gap.covers(saved, actual, since, birthday, limit, end), db, node, scope, desc, birthday, end, Bool.pick(String, String.eq(saved, actual), address, ""))
    case Some{Json.Arr{[]}}:
      rescan(db, node, scope, desc, birthday, end, "")
    case _:
      IO.die(Unit, 1, "Invalid scan receipt")

def ensure(+db: U32, node: Core.Node, +scope: String, +desc: String, birthday: Nat, end: Nat, scanned: Nat) -> IO(Unit):
  do IO<Unit>:
    row : String <- Store.scalar(db, "SELECT coalesce((SELECT json_array(address,label,birthday,end_idx) FROM scan_receipts WHERE desc=? AND wallet=?),'[]')", [desc, scope])
    check(Json.parse.strict.unique.bytes(Bytes.from_string(row), 2), db, node, scope, desc, birthday, end, scanned)

import Base
import ./evm-outcome.bend as O
import ./evm.bend as E
import ./evm-domain.bend as Domain
import ./core.bend as Core
import ./rpc.bend as Rpc
import ./watch.bend as W
import ./store.bend as Store
import ./approval.bend as A
import bend-kit-json@0.7.3.3/json.bend as Json

type View is Data:
  View{result: O.Outcome, pending: String, current: String, latest: String}

def lookup(+db: U32, node: Core.Node, sender: String, +hash: String) -> IO(O.Seen):
  do IO<O.Seen>:
    tx : Json.Val <- Rpc.get(node, "eth_getTransactionByHash", [W.string(hash)])
    +found : String <- Store.scalar(db, "SELECT CASE WHEN t='null' THEN 'absent' WHEN t->>'hash'=?2 AND lower(t->>'from')=?3 AND json_type(t,'$.blockHash')='null' THEN 'pending' ELSE 'invalid' END FROM (SELECT ?1 AS t)", [Rpc.json(tx), hash, sender])
    return Bool.pick(O.Seen, String.eq(found, "absent"), O.Absent{}, Bool.pick(O.Seen, String.eq(found, "pending"), O.Pending{hash}, O.Invalid{}))

def receipt(missing: Bool, +db: U32, node: Core.Node, sender: String, +hash: String, +doc: String) -> IO(O.Seen):
  match missing:
    case True{}: lookup(db, node, sender, hash)
    case False{}:
      do IO<O.Seen>:
        +height : String <- Store.scalar(db, "SELECT CASE WHEN r->>'transactionHash'=?2 AND lower(r->>'from')=?3 AND r->>'status' IN ('0x0','0x1') AND json_type(r,'$.blockNumber')='text' AND r->>'blockNumber'<>'0x0' THEN r->>'blockNumber' ELSE '' END FROM (SELECT ?1 AS r)", [doc, hash, sender])
        block : String <- Store.scalar(db, "SELECT coalesce(?->>'blockHash','')", [doc])
        status : String <- Store.scalar(db, "SELECT coalesce(?->>'status','')", [doc])
        plan : String <- Store.scalar(db, "SELECT plan FROM evm_attempts WHERE txid=?", [hash])
        return Bool.pick(O.Seen, String.is_empty(height), O.Invalid{}, O.Mined{O.Receipt{plan, hash, String.eq(status, "0x1"), height, block, doc}})

def observe(db: U32, +node: Core.Node, sender: String, +hash: String) -> IO(O.Seen):
  match hash:
    case SNil{}: IO.pure(O.Seen, O.Absent{})
    case _:
      do IO<O.Seen>:
        reply : Json.Val <- Rpc.get(node, "eth_getTransactionReceipt", [W.string(hash)])
        +doc : String = Rpc.json(reply)
        receipt(String.eq(doc, "null"), db, node, sender, hash, doc)

def siblings(rows: List<&2, String>, +db: U32, +node: Core.Node, +sender: String) -> IO(List<&2, O.Seen>):
  match rows:
    case Nil{}: IO.pure(List<&2, O.Seen>, [])
    case Con{"", _}: IO.pure(List<&2, O.Seen>, [])
    case Con{hash, rest}:
      do IO<List<&2, O.Seen>>:
        seen : O.Seen <- observe(db, node, sender, hash)
        tail : List<&2, O.Seen> <- siblings(rest, db, node, sender)
        return seen <> tail

def pool(xs: List<&2, O.Seen>) -> String:
  match xs:
    case Nil{}: ""
    case Con{O.Pending{hash}, rest}: " " ++ hash ++ pool(rest)
    case Con{_, rest}: pool(rest)

def pending(hyper: Bool, node: Core.Node, sender: String) -> IO(String):
  match hyper:
    case True{}: IO.pure(String, "")
    case False{}: E.read(node, "eth_getTransactionCount", sender, E.tag(Domain.Pending{}))

def scan(+db: U32, +node: Core.Node, hyper: Bool, +sender: String, +nonce: String, hash: String, others: List<&2, String>) -> IO(View):
  do IO<View>:
    +seen : O.Seen <- observe(db, node, sender, hash)
    +rest : List<&2, O.Seen> <- siblings(others, db, node, sender)
    +next : String <- pending(hyper, node, sender)
    +latest : String <- E.read(node, "eth_getTransactionCount", sender, E.tag(Domain.Latest{}))
    used : String <- Store.scalar(db, "SELECT CASE WHEN (length(?1),?1)>(length(?2),?2) THEN 'yes' ELSE 'no' END", [latest, nonce])
    return View{O.decide(seen, rest, String.eq(used, "yes")), pool(seen <> rest), Bool.pick(String, String.is_empty(next), latest, next), latest}

def stable(view: View) -> View:
  match view:
    case View{O.Open{_}, _, _, _}: View{O.Unknown{}, "", "", ""}
    case other: other

def again(+view: View, db: U32, node: Core.Node, hyper: Bool, sender: String, nonce: String, hash: String, others: List<&2, String>) -> IO(View):
  match view:
    case View{O.Consumed{}, _, _, _}:
      do IO<View>:
        next : View <- scan(db, node, hyper, sender, nonce, hash, others)
        return stable(next)
    case _: IO.pure(View, view)

def family(+mode: A.Mode, +db: U32, +node: Core.Node, +hyper: Bool, +sender: String, +nonce: String, +hash: String, id: String) -> IO(View):
  do IO<View>:
    rows : String <- Store.scalar(db, "SELECT coalesce(group_concat(txid,','),'') FROM family WHERE id<>?", [id])
    +others : List<&2, String> = String.split(rows, ',')
    +tip : String <- E.block(node, "latest")
    first : View <- scan(db, node, hyper, sender, nonce, hash, others)
    view : View <- again(first, db, node, hyper, sender, nonce, hash, others)
    pair : String & String <- E.canonical(db, node, tip, "Family status is unknown", "Family status is unknown")
    A.check(mode, E.unchanged(tip, pair), "Family status is unknown. The chain changed")
    return view

import Base
import ./abi.bend as ABI
import ./base-fees.bend as Fees
import ./result.bend as R
import ../decoding.bend as D

def word(raw: Maybe<&2,D.Octets>, command: String) -> IO(D.Octets):
  match raw:
    case Some{xs}: IO.pure(D.Octets,List.reverse(&2,Nat,xs))
    case None{}: R.fail(D.Octets,command,"storage","Invalid saved Base fee evidence")

def saved(+db: U32, +id: String, +command: String, execution: D.Octets) -> IO(String):
  do IO<String>:
    +block : String <- R.scalar(db,command,"SELECT coalesce((SELECT f.block FROM base_fees f JOIN evm_plans e ON f.plan=e.id AND f.raw=e.raw AND f.block=e.block JOIN evm_accounts a ON a.name=e.name AND a.genesis=e.genesis AND a.tip=e.block WHERE e.id=?),'')",[id])
    R.require(Maybe.is_some(&2,D.Octets,ABI.decode(block)),command,"stale","Stale Base fee estimate. Sync and prepare again.")
    data : String <- R.scalar(db,command,"SELECT data FROM base_fees WHERE plan=?",[id])
    operator : String <- R.scalar(db,command,"SELECT operator FROM base_fees WHERE plan=?",[id])
    d : D.Octets <- word(ABI.decode(data),command)
    o : D.Octets <- word(ABI.decode(operator),command)
    return Fees.report(Fees.Quote{execution,d,o},block)

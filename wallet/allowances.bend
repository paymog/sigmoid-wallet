import Base
import ../evm/intent.bend as I
import ./allowance.bend as A
import ./result.bend as R
import ./plan.bend as Plan
import ./queries.bend as Q
import ../evm/asset.bend as Asset
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

def reason() -> String:
  "Only spenders you asked about are shown."

def item(values: List<&2, String>) -> IO(String):
  match values:
    case [d,g,c,o,+b,e,r,k,p,t,body]:
      +saved : A.Snapshot = A.At{Asset.Contract{d,g,c},o,b}
      +asset : Asset.Asset = Asset.Contract{e,r,k}
      +owner = p
      stale = Bool.pick(String, A.current(saved,A.At{asset,owner,t}), "false", "true")
      do IO<String>:
        R.require(A.current(saved,A.At{asset,owner,b}), "evm-allowances", "storage", "Saved allowance does not match this account or token")
        return "{\"stale\":" ++ stale ++ "," ++ String.drop(body,1n)
    case _:
      R.fail(String, "evm-allowances", "storage", "Incomplete saved allowance")

def rows(count: Nat, +stmt: U32, acc: String, sep: String) -> IO(String):
  match count:
    case 0n: IO.pure(String, acc)
    case 1n+k:
      do IO<String>:
        found : Bool <- R.sql(Bool, "evm-allowances", SQL.stmt.step(stmt))
        R.require(found, "evm-allowances", "storage", "Missing saved token or account")
        values : List<&2, String> <- Plan.columns(11n,stmt,0)
        row : String <- item(values)
        rows(k,stmt,row ++ sep ++ acc,",")

def collect(count: Maybe<&2, Nat>, db: U32, name: String) -> IO(String):
  match count:
    case None{}: R.fail(String,"evm-allowances","storage","Invalid allowance count")
    case Some{n}:
      do IO<String>:
        +stmt : U32 <- R.sql(U32,"evm-allowances",SQL.stmt.prepare(db,Q.allowances()))
        R.bind([name],"evm-allowances",stmt,1)
        text : String <- rows(n,stmt,"","")
        R.sql(Unit,"evm-allowances",SQL.stmt.finalize(stmt))
        return text

def saved(+db: U32, +name: String) -> IO(String):
  do IO<String>:
    count : String <- R.scalar(db,"evm-allowances","SELECT CAST(count(*) AS TEXT) FROM erc20_allowances WHERE name=?",[name])
    collect(Nat.read(count),db,name)

def list(+db: U32, +name: String) -> IO(String):
  do IO<String>:
    chain : String <- R.scalar(db,"evm-allowances","SELECT chain FROM profiles WHERE name=? AND chain IN ('eth','hype','base')",[name])
    R.require(Bool.not(String.eq(chain,"base")),"evm-allowances","unsupported",I.unsupported())
    any : Bool <- R.present(~(h => c => s => a => R.scalar(h,c,s,a)),db,"evm-allowances","erc20_allowances","name=?",[name])
    text : String <- Bool.pick(Unit -> IO(String),any,_ => saved(db,name),_ => IO.pure(String,""))(Unit{})
    return "{\"complete\":false,\"reason\":" ++ R.quote(reason()) ++ ",\"allowances\":[" ++ text ++ "]}"

def local(file: String, +name: String) -> IO(Unit):
  do IO<Unit>:
    R.require(R.public(name,32n),"evm-allowances","usage","Invalid profile name")
    +db : U32 <- R.open(file,"evm-allowances")
    version : String <- R.scalar(db,"evm-allowances","SELECT CAST(user_version AS TEXT) FROM pragma_user_version",[])
    R.require(String.eq(version,"1"),"evm-allowances","storage","Unsupported wallet database version")
    value : String <- list(db,name)
    R.sql(Unit,"evm-allowances",SQL.db.close(db))
    IO.print(R.encode(R.Success{"evm-allowances",value}))

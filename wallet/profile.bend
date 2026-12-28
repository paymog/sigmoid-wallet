import Base
import ./snapshot.bend as Snapshot
import ./account.bend as Account
import ../evm/intent.bend as I
import ./store.bend as Store
import ../input.bend as Input
import ../bitcoin/bip32.bend as Bip
import ../bitcoin/address.bend as Addr
import ../btc/path.bend as Btc
import ../evm/path.bend as Evm

def name_ok(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+c}, rest}:
      digit = U32.is_le(48, c) && U32.is_le(c, 57)
      lower = U32.is_le(97, c) && U32.is_le(c, 122)
      upper = U32.is_le(65, c) && U32.is_le(c, 90)
      (digit || lower || upper || U32.is_eq(c, 45) || U32.is_eq(c, 95)) && name_ok(rest)

def sol_path(steps: List<&2, Bip.Step>) -> Bool:
  match steps:
    case [Bip.Step{purpose, True{}}, Bip.Step{coin, True{}}, Bip.Step{_, True{}}]:
      Nat.is_eq(purpose, 44n) && Nat.is_eq(coin, 501n)
    case [Bip.Step{purpose, True{}}, Bip.Step{coin, True{}}, Bip.Step{_, True{}}, Bip.Step{_, True{}}]:
      Nat.is_eq(purpose, 44n) && Nat.is_eq(coin, 501n)
    case _:
      False{}

def btc_path(m: Maybe<&2, Bool>, kind: String) -> Bool:
  match m:
    case Some{tap}:
      String.eq(kind, Bool.pick(String, tap, "P2TR", "P2WPKH"))
    case None{}:
      False{}

def path_ok(btc: Bool, sol: Bool, chain: String, network: String, kind: String, steps: List<&2, Bip.Step>) -> Bool:
  match btc sol:
    case True{} _:
      net = Bool.pick(Addr.Network, String.eq(network, "mainnet"), Addr.Main{}, Addr.Signet{})
      btc_path(Btc.kind(steps, False{}, net), kind)
    case _ True{}:
      sol_path(steps)
    case _ _:
      Maybe.is_some(&2, I.Network, I.lookup(chain ++ ":" ++ network)) && Evm.valid(steps)

def save(file: String, +name: String, +account: Account.Account, +path: String) -> IO(Unit):
  Account.Account{+chain, +net, +address, kind, _} = account
  do IO<Unit>:
    Input.check(Nat.is_lt(0n, String.length(name)) && Nat.is_le(String.length(name), 32n) && name_ok(name), "Use 1-32 letters, digits, underscores or hyphens for a profile name")
    Input.bound_path(path)
    +steps : List<&2, Bip.Step> <- Input.require(List<&2, Bip.Step>, Bip.path.read(path), "Invalid derivation path")
    Input.check(String.eq(path, Bip.path.show(steps)) && path_ok(String.eq(chain, "btc"), String.eq(chain, "sol"), chain, net, kind, steps), "Path does not match the account type and network")
    +db : U32 <- Store.open(file)
    Store.execute(db, "INSERT INTO profiles(name,chain,network,address,path) VALUES(?,?,?,?,?)", Snapshot.profile(name, account, path))
    Store.finish(db)
    IO.print("v1:" ++ chain ++ ":" ++ net ++ ":" ++ address ++ ":" ++ path)

def create(file: String, name: String, chain: String, net: String, address: String, path: String) -> IO(Unit):
  do IO<Unit>:
    account : Account.Account <- Input.require(Account.Account, Account.inspect(chain, net, address), "Expected a public address on a supported network")
    save(file, name, account, path)

def load(fields: List<&2, String>, file: String, name: String) -> IO(Unit):
  match fields:
    case Con{"v1", Con{chain, Con{net, Con{address, Con{path, Nil{}}}}}}:
      create(file, name, chain, net, address, path)
    case _:
      IO.die(Unit, 1, "Expected a v1 public profile")

def select(file: String, +name: String, +chain: String, +net: String) -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- Store.open(file)
    +address : String <- Store.scalar(db, "SELECT coalesce((SELECT address FROM profiles WHERE name=? AND chain=? AND network=?),'')", [name, chain, net])
    Input.check(Bool.not(String.is_empty(address)), "No public profile named " ++ name ++ " on this chain and network")
    Store.execute(db, "INSERT OR REPLACE INTO selected(chain,network,name) VALUES(?,?,?)", [chain, net, name])
    Store.finish(db)
    IO.print(address)

def list(file: String) -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- Store.open(file)
    rows : String <- Store.scalar(db, "SELECT coalesce(group_concat(line,char(10)),'') FROM (SELECT CASE WHEN s.name IS NULL THEN '- ' ELSE '* ' END || p.name || ' v1:' || p.chain || ':' || p.network || ':' || p.address || ':' || p.path AS line FROM profiles p LEFT JOIN selected s USING(chain,network,name) ORDER BY p.name)", [])
    Store.finish(db)
    IO.print(rows)

def usage() -> String:
  "sigmoid-wallet --db FILE list | create NAME CHAIN --network NETWORK ADDRESS --path PATH | import NAME RECORD | select NAME CHAIN --network NETWORK"

def invalid() -> IO(Unit):
  IO.die(Unit, 2, usage())

def run(args: List<String>, file: String) -> IO(Unit):
  match args:
    case [cmd]:
      Bool.pick(Unit -> IO(Unit), String.eq(cmd, "list"), _ => list(file), _ => invalid())(Unit{})
    case [cmd, name, chain, flag, net, address, opt, path]:
      ok = String.eq(cmd, "create") && String.eq(flag, "--network") && String.eq(opt, "--path")
      Bool.pick(Unit -> IO(Unit), ok, _ => create(file, name, chain, net, address, path), _ => invalid())(Unit{})
    case [cmd, name, record]:
      Bool.pick(Unit -> IO(Unit), String.eq(cmd, "import"), _ => load(String.split(record, ':'), file, name), _ => invalid())(Unit{})
    case [cmd, name, chain, flag, net]:
      Bool.pick(Unit -> IO(Unit), String.eq(cmd, "select") && String.eq(flag, "--network"),
        _ => select(file, name, chain, net), _ => invalid())(Unit{})
    case _: invalid()

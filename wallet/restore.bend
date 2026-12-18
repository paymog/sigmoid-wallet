import Base
import ./store.bend as Store
import ./reserve.bend as Reserve
import ./cursor.bend as C
import ./sync.bend as Sync
import ../input.bend as Input

def floor(+text: String, +gap: Nat) -> IO(Nat):
  do IO<Nat>:
    +n : Nat <- Input.require(Nat, Nat.read(text), "Expected next unissued index")
    Input.check(String.eq(text, Nat.show(n)) && Nat.is_le(Nat.add(n, gap), 1000000n), "Incomplete history: range and gap exceed Core limit")
    return n

# The first key origin of the descriptor. For multisig it is the first cosigner.
def fingerprint(fields: List<&2, String>) -> String:
  match fields:
    case Con{_, Con{origin, _}}:
      String.take(origin, 8n)
    case _:
      ""

def run(args: List<String>, +file: String, +name: String, +network: String, port: String, cookie: String) -> IO(Unit):
  match args:
    case [wallet, birthday, +limit, +known, receive, change]:
      do IO<Unit>:
        +gap : Nat <- Input.require(Nat, Nat.read(limit), "Invalid gap")
        Input.check(Nat.is_lt(0n, gap) && Nat.is_le(gap, 1000n), "Invalid gap")
        a : Nat <- floor(receive, gap)
        b : Nat <- floor(change, gap)
        +db : U32 <- Store.open(file)
        +desc : String <- Store.scalar(db, "SELECT receive FROM descriptors JOIN profiles USING(name) WHERE name=? AND network=?", [name, network])
        Input.check(String.eq(known, fingerprint(String.split(desc, '['))), "Recovery fingerprint mismatch")
        +key : String <- Reserve.identity(db, desc)
        current : C.Cursors <- Reserve.cursors(db, key)
        Store.execute(db, "INSERT OR IGNORE INTO recovering VALUES(?)", [key])
        Reserve.commit(db, key, C.restore(current, C.Cursors{a, b}))
        Sync.run(file, name, network, port, cookie, wallet, birthday, limit)
        +done : U32 <- Store.open(file)
        Store.execute(done, "DELETE FROM recovering WHERE xpub=?", [key])
        Store.finish(done)
        IO.print("Restored on-chain history within the supplied ranges and gap. Local labels, plans and unused reservations cannot be inferred from the chain.")
    case _:
      IO.die(Unit, 2, "Expected CORE_WALLET BIRTHDAY GAP FINGERPRINT NEXT_RECEIVE NEXT_CHANGE")

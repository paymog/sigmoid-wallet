import Base
import ./account.bend as A
import ./sol-history.bend as H
import ../hype/intent.bend as I

def profile(name: String, account: A.Account, path: String) -> List<&2, String>:
  A.Account{chain, net, address, _, _} = account
  [name, chain, net, address, path]

def label(complete: Bool) -> String:
  Bool.pick(String, complete, "complete", "incomplete")

def evm(name: String, root: String, tip: String, balance: String, nonce: String, base: String, genesis_seen: Bool) -> List<&2, String>:
  [name, root, tip, balance, nonce, base, label(genesis_seen)]

def sol(name: String, balance: String, hash: String, expiry: String, first: Nat, limit: Nat, signatures: List<&2, String>) -> List<&2, String>:
  [name, balance, hash, expiry, label(H.complete(first, limit, signatures))]

def hyper(name: String, main: Bool, index: String, units: String, escrow: String, start: Nat, rows: Nat) -> List<&2, String>:
  [name, I.token(main), index, units, escrow, label(Nat.is_eq(start, 0n) && Nat.is_lt(rows, 2000n))]

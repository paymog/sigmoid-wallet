import Base
import ./snapshot.bend as S
import ./account.bend as A

import ./sol-history-proof.bend as Page
import ./evm-domain.bend as D
import ../hype/intent.bend as I

def fields(row: List<&2, String>) -> List<&2, String>:
  List.drop(&2, String, row, 1n)

law identity:
  for name: String
  for +chain: String
  for +net: String
  for +address: String
  for kind: String
  for payload: List<&2, Nat>
  for +path: String
  {fields(S.profile(name, A.Account{chain, net, address, kind, payload}, path)) == [chain, net, address, path] : List<&2, String>}

def identity(name, chain, net, address, kind, payload, path):
  {==}

law evm_window:
  for +name: String
  for +root: String
  for +tip: String
  for +balance: String
  for +nonce: String
  for +base: String
  for +height: Nat
  for +hash: String
  {fields(S.evm(name, root, tip, balance, nonce, base, D.complete(height, hash, root))) ==
    [root, tip, balance, nonce, base, Bool.pick(String, Nat.is_eq(height, 0n) && String.eq(hash, root), "complete", "incomplete")] : List<&2, String>} &
  {fields(S.evm(name, root, tip, balance, nonce, base, False{})) == [root, tip, balance, nonce, base, "incomplete"] : List<&2, String>}

def evm_window(name, root, tip, balance, nonce, base, height, hash):
  ({==}, {==})

law sol_window:
  for +name: String
  for +balance: String
  for +hash: String
  for +expiry: String
  for +first: Nat
  for +limit: Nat
  for +rows: List<&2, String>
  {fields(S.sol(name, balance, hash, expiry, first, limit, rows)) ==
    [balance, hash, expiry, Bool.pick(String, Nat.is_eq(first, 0n) && Nat.is_lt(List.length(&2, String, rows), limit), "complete", "incomplete")] : List<&2, String>}

def sol_window(name, balance, hash, expiry, first, limit, rows):
  %Page.coverage(first, limit, rows) : {fields(S.sol(name, balance, hash, expiry, first, limit, rows)) == [balance, hash, expiry, S.label(_)] : List<&2, String>}
  {==}

law hyper_window:
  for name: String
  for +main: Bool
  for +index: String
  for +units: String
  for +escrow: String
  for +start: Nat
  for +rows: Nat
  {fields(S.hyper(name, main, index, units, escrow, start, rows)) ==
    [I.token(main), index, units, escrow, Bool.pick(String, Nat.is_eq(start, 0n) && Nat.is_lt(rows, 2000n), "complete", "incomplete")] : List<&2, String>}

def hyper_window(name, main, index, units, escrow, start, rows):
  {==}

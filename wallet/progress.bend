import Base
import ./merge.bend as M
import ./evidence.bend as E
import ./keypath.bend as K
import ../bitcoin/bip32.bend as Bip
import ./returned.bend as R
import ../bitcoin/psbt.bend as P
import ../decoding.bend as Decode

def has_signature(maps: M.Maps) -> Bool:
  match maps:
    case Nil{}: False{}
    case Con{m, rest}: Bool.not(R.empty(P.in.partial_sigs(m))) || has_signature(rest)

def signed(+fp: R.Octets, +account: R.Octets, origins: List<&2, P.Derivation>, +keys: List<&2, R.Octets>) -> Bool:
  match origins:
    case Nil{}: False{}
    case Con{P.Derivation{pk, origin}, rest}:
      (E.owned(fp, account, False{}, Some{origin}) && R.listed(pk, keys)) || signed(fp, account, rest, keys)

def every(+fp: R.Octets, +account: R.Octets, maps: M.Maps) -> Bool:
  match maps:
    case Nil{}: True{}
    case Con{+m, rest}:
      signed(fp, account, P.in.bip32_derivations(m), R.sig_keys(P.in.partial_sigs(m))) && every(fp, account, rest)

def rows(origins: List<&2, P.Derivation>, +maps: M.Maps, sep: String) -> String:
  match origins:
    case Nil{}: ""
    case Con{P.Derivation{_, P.Origin{+fp, +path}}, rest}:
      +account = List.take(&2, Nat, path, Nat.sub(List.length(&2, Nat, path), 2n))
      sep ++ "{\"fingerprint\":\"" ++ Decode.hex_encode(fp) ++ "\",\"path\":\"" ++ Bip.path.show(K.decode(account)) ++ "\",\"signed\":" ++ Bool.pick(String, every(fp, account, maps), "true", "false") ++ "}" ++ rows(rest, maps, ",")

def complete(saved: P.Psbt, out: P.Psbt) -> String:
  Bool.pick(String, R.accept(saved, out), "true", "false")

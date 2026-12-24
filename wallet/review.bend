import Base
import ./plan.bend as Plan
import ./identity.bend as I
import ./result.bend as R
import ./account.bend as A
import ./review-btc.bend as Bitcoin
import ../spend/facts.bend as F
import ../decoding.bend as D
import ../evm/policy.bend as E
import ../evm/intent.bend as Eth
import ../evm/token.bend as T
import ../evm/deposit.bend as Deposit
import ../sol/policy.bend as S
import ../sol/message.bend as M
import ../sol/shape.bend as H
import ../sol/ata.bend as Ata
import ../sol/address.bend as Address
import ../sol/token.bend as Token
import ../hype/policy.bend as Spot
import ../hype/intent.bend as Hyper

def optional(ok: Bool, sql: String) -> String:
  Bool.pick(String, ok, " UNION ALL SELECT id FROM " ++ sql, "")

def plans(+db: U32, name: String, +command: String) -> IO(String):
  do IO<String>:
    +t : String <- R.scalar(db, command, "SELECT ','||group_concat(name)||',' FROM sqlite_master WHERE type='table'", [])
    +unsigned : Bool = String.eq(command, "plans")
    +prepared : String = Bool.pick(String, unsigned, " AND state='prepared'", "")
    evm : String = Bool.pick(String, unsigned && Plan.has(t, "evm_attempts"), " AND NOT EXISTS(SELECT 1 FROM evm_attempts WHERE plan=e.id)", "")
    sol : String = Bool.pick(String, unsigned && Plan.has(t, "sol_attempts"), " AND NOT EXISTS(SELECT 1 FROM sol_attempts WHERE plan=s.id)", "")
    sql : String = "SELECT json_object('plans',json_group_array(id)) FROM (SELECT '' AS id WHERE 0 AND ?1 IS NULL" ++
      optional(Plan.has(t, "plans"), "plans WHERE name=?1" ++ prepared) ++
      optional(Plan.has(t, "evm_plans"), "evm_plans e WHERE name=?1" ++ prepared ++ evm) ++
      optional(Plan.has(t, "sol_plans"), "sol_plans s WHERE name=?1" ++ sol) ++
      optional(Plan.has(t, "hyper_plans"), "hyper_plans JOIN profiles USING(network) WHERE name=?1 AND chain='hype' AND lower(address)=sender" ++ prepared) ++ " ORDER BY id)"
    R.scalar(db, command, sql, [name])

def accept(-X: Data, result: Result<&2, &2, String, X>) -> IO(X):
  match result:
    case Done{x}: IO.pure(X, x)
    case Fail{error}: R.fail(X, "review", "storage", error)

def outputs(rows: List<&2, F.Payment>, +asset: String, sep: String) -> String:
  match rows:
    case Nil{}: ""
    case Con{F.Payment{to, amount}, rest}:
      sep ++ Bitcoin.output(to, False{}, asset, F.decimal(amount)) ++ outputs(rest, asset, ",")

def facts(f: F.Facts, asset: String, checks: String) -> String:
  F.Facts{_, _, _, _, payments, fee} = f
  Bitcoin.details(outputs(payments, asset, ""), "maximum", F.decimal(fee), "null", checks)

def tracked(+db: U32, +profile: String, +id: String, +sol: Bool, reference: String) -> IO(String):
  +table = Bool.pick(String, sol, "spl", "erc20")
  +clause = Bool.pick(String, sol, "name=?1 AND mint=?2 AND network=(SELECT network FROM profiles WHERE name=?1)", "name=?1 AND lower(contract)=?2 AND genesis=(SELECT genesis FROM evm_plans WHERE id=?3) AND domain=(SELECT chain||':'||network FROM profiles WHERE name=?1)")
  +args : List<&2, String> = [profile,id,reference]
  do IO<String>:
    found : Bool <- R.present(~(handle => cmd => sql => values => R.scalar(handle, cmd, sql, values)), db, "review", table, clause, Bool.pick(List<&2, String>, sol, [profile,id], args))
    prefix : String = "{\"kind\":\"token\",\"id\":" ++ R.quote(id) ++ ","
    precision : String = Bool.pick(String, sol, "scale=?3", "CAST(CAST(scale AS INTEGER) AS TEXT)=scale AND CAST(scale AS INTEGER) BETWEEN 0 AND 255")
    sql : String = "SELECT json_object('name',CASE WHEN count(*)=1 THEN id END,'decimals',CASE WHEN count(*)=1 AND " ++ precision ++ " THEN CAST(scale AS INTEGER) END) FROM " ++ table ++ " WHERE " ++ clause
    data : String <- Bool.pick(Unit -> IO(String), found, _ => R.scalar(db, "review", sql, args), _ => IO.pure(String, "{\"name\":null,\"decimals\":null}"))(Unit{})
    return prefix ++ String.drop(data, 1n)

def erc20(accepted: E.Accepted<T.Payment>, db: U32, profile: String, name: String) -> IO(String):
  E.Accepted{T.Payment{_, _, _, _, _, contract, _, _}, _, _, _, f} = accepted
  do IO<String>:
    asset : String <- tracked(db, profile, "0x" ++ D.hex_encode(contract), False{}, name)
    return facts(f, asset, Bitcoin.signed("Network, token contract and fee limit"))

def native(accepted: E.Accepted<Eth.Plan>) -> String:
  E.Accepted{plan, _, _, _, f} = accepted
  label = Bool.pick(String, E.deposit(plan), "HyperCore deposit address and amount precision", "Network and fee limit")
  facts(f, Bitcoin.native("18"), Bitcoin.signed(label))

def evm(token: Bool, db: U32, profile: String, name: String, net: Eth.Network, signer: String, raw: D.Octets) -> IO(String):
  match token:
    case True{}:
      do IO<String>:
        accepted : E.Accepted<T.Payment> <- accept(E.Accepted<T.Payment>, E.decide_token(raw, net, signer))
        erc20(accepted, db, profile, name)
    case False{}:
      do IO<String>:
        accepted : E.Accepted<Eth.Plan> <- accept(E.Accepted<Eth.Plan>, E.decide(raw, net, signer, Deposit.scale()))
        return native(accepted)

def accounts(token: Bool, +msg: D.Octets, payer: D.Octets) -> IO(S.Accounts):
  match token:
    case False{}: IO.pure(S.Accounts, S.Sol{})
    case True{}:
      do IO<S.Accounts>:
        +mint : D.Octets = H.mint(msg)
        source : D.Octets <- Ata.account(payer, mint)
        dest : D.Octets <- Ata.account(H.owner(msg), mint)
        return S.Spl{source, dest}

def sol_asset(review: S.Review, db: U32, profile: String) -> IO(String):
  match review:
    case S.NativeLines{_}: IO.pure(String, Bitcoin.native("9"))
    case S.TokenLines{Token.Checked{_, _, _, mint, _, _, _, decimals}}: tracked(db, profile, M.address(mint), True{}, Nat.show(decimals))

def sol_facts(accepted: S.Accepted, db: U32, profile: String, ok: Bool) -> IO(String):
  S.Accepted{_, f, review, _} = accepted
  do IO<String>:
    asset : String <- sol_asset(review, db, profile)
    return facts(f, asset, Bitcoin.wallet("Recent blockhash matches the plan", ok) ++ Bitcoin.signed("Payer and transfer instructions"))

def sol(packet: S.Input, db: U32, profile: String, signer: String, network: String, hash: String) -> IO(String):
  S.Packet{token, +msg} = packet
  do IO<String>:
    +payer : D.Octets <- Bitcoin.required(D.Octets, Address.decode(signer), "Invalid payer")
    keys : S.Accounts <- accounts(token, msg, payer)
    accepted : S.Accepted <- accept(S.Accepted, S.decide(keys, "sol:" ++ network, msg, payer))
    sol_facts(accepted, db, profile, String.eq(M.recent_hash(msg), hash))

def spot(accepted: Spot.Accepted, main: Bool) -> String:
  Spot.Accepted{_, f, _} = accepted
  asset = "{\"kind\":\"token\",\"name\":\"HYPE\",\"id\":" ++ R.quote(Hyper.token(main)) ++ ",\"decimals\":8}"
  facts(f, asset, Bitcoin.signed("HyperCore spot transfer and network"))

def decode(spot_send: Bool, bitcoin: Bool, evm_payment: Bool, db: U32, profile: String, plan: I.Plan, hash: String, path: String) -> IO(String):
  match spot_send bitcoin evm_payment:
    case True{} _ _:
      I.Plan{_, network, signer, _, text} = plan
      +main = String.eq(network, "mainnet")
      do IO<String>:
        accepted : Spot.Accepted <- accept(Spot.Accepted, Spot.decide(main, signer, text))
        return spot(accepted, main)
    case _ True{} _: Bitcoin.review(db, plan, path)
    case _ _ True{}:
      I.Plan{+chain, +network, signer, name, +text} = plan
      +token = String.starts_with(text, "erc20:0x")
      +main = String.eq(network, "mainnet")
      net = Bool.pick(Eth.Network, String.eq(chain, "eth"), Bool.pick(Eth.Network, main, Eth.Ethereum{}, Eth.Sepolia{}), Bool.pick(Eth.Network, main, Eth.HyperEVMMainnet{}, Eth.HyperEVM{}))
      do IO<String>:
        R.require(token || String.starts_with(text, "0x"), "review", "storage", "Invalid saved EVM payment")
        R.require(Nat.is_le(String.length(text), Bool.pick(Nat, token, 390n, 354n)), "review", "storage", "Oversize EVM request")
        raw : D.Octets <- Bitcoin.required(D.Octets, D.hex(String.drop(text, Bool.pick(Nat, token, 8n, 2n))), "Invalid transaction hex")
        evm(token, db, profile, name, net, signer, raw)
    case _ _ _:
      I.Plan{_, network, signer, _, text} = plan
      do IO<String>:
        packet : S.Input <- accept(S.Input, S.packet(text))
        sol(packet, db, profile, signer, network, hash)

def render(saved: Plan.Saved, db: U32) -> IO(String):
  Plan.Saved{+family, +profile, +state, +plan, path, hash, identity} = saved
  I.Plan{+chain, +network, +address, name, _} = plan
  valid = Maybe.is_some(&2, A.Account, A.inspect(chain, network, address)) || (String.eq(chain, "btc") && A.script_hash(network, address))
  do IO<String>:
    R.require(valid, "review", "storage", "Invalid saved account or network")
    details : String <- decode(String.eq(family, "hypercore"), String.eq(family, "bitcoin"), String.eq(family, "evm"), db, profile, plan, hash, path)
    repeat : Bool = String.eq(state, "missing") || (String.eq(family, "bitcoin") && String.eq(state, "attempting"))
    status : String = Bool.pick(String, repeat, Bitcoin.check("Only retry the same signed payment", "wallet", "unknown"), Bitcoin.wallet("Plan is still unsigned", String.eq(state, "prepared")))
    return "{\"identity\":" ++ R.quote(identity) ++ ",\"chain\":" ++ R.quote(chain) ++ ",\"network\":" ++ R.quote(network) ++ ",\"profile\":" ++ R.quote(profile) ++ ",\"name\":" ++ R.quote(name) ++ ",\"state\":" ++ R.quote(state) ++ details ++ status ++ "]}"

def review(+db: U32, id: String) -> IO(String):
  do IO<String>:
    saved : Plan.Saved <- Plan.load(db, "review", id)
    render(saved, db)

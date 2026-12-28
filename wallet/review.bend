import Base
import ./base-saved.bend as SavedFees
import ../amount-word.bend as AWord
import ./plan.bend as Plan
import ./vault-plan.bend as Vault
import ../evm/vault.bend as V
import ./identity.bend as I
import ./result.bend as R
import ./account.bend as A
import ./review-btc.bend as Bitcoin
import ../spend/facts.bend as F
import ../spend/rules.bend as Rules
import ../spend/ceiling.bend as Ceiling
import bend-kit-int@0.2.0.0/int.bend as Int
import ../decoding.bend as D
import ../evm/policy.bend as E
import ../evm/intent.bend as Eth
import ../evm/token.bend as T
import ../evm/grant.bend as Grant
import ../evm/swap.bend as Swap
import ../amount.bend as Amount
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

def plans(+db: U32, name: String) -> IO(String):
  do IO<String>:
    +t : String <- R.scalar(db, "plans", "SELECT ','||group_concat(name)||',' FROM sqlite_master WHERE type='table'", [])
    +prepared : String = " AND state='prepared'"
    evm : String = Bool.pick(String, Plan.has(t, "evm_attempts"), " AND NOT EXISTS(SELECT 1 FROM evm_attempts WHERE plan=e.id)", "")
    sol : String = Bool.pick(String, Plan.has(t, "sol_attempts"), " AND NOT EXISTS(SELECT 1 FROM sol_attempts WHERE plan=s.id)", "")
    sql : String = "SELECT json_object('plans',json_group_array(id)) FROM (SELECT '' AS id WHERE 0 AND ?1 IS NULL" ++
      optional(Plan.has(t, "plans"), "plans WHERE name=?1" ++ prepared) ++
      optional(Plan.has(t, "evm_plans"), "evm_plans e WHERE name=?1" ++ prepared ++ evm) ++
      optional(Plan.has(t, "sol_plans"), "sol_plans s WHERE name=?1" ++ sol) ++
      optional(Plan.has(t, "hyper_plans"), "hyper_plans JOIN profiles USING(network) WHERE name=?1 AND chain='hype' AND lower(address)=sender" ++ prepared) ++ " ORDER BY id)"
    R.scalar(db, "plans", sql, [name])

def accept(-X: Data, result: Result<&2, &2, String, X>) -> IO(X):
  match result:
    case Done{x}: IO.pure(X, x)
    case Fail{error}: R.fail(X, "review", "storage", error)

def outputs(rows: List<&2, F.Payment>, +asset: String, sep: String) -> String:
  match rows:
    case Nil{}: ""
    case Con{F.Payment{to, amount}, rest}:
      sep ++ Bitcoin.output(to, False{}, asset, F.decimal(amount)) ++ outputs(rest, asset, ",")

def cap(+text: String, sol: Bool) -> IO(Maybe<&2, Word(256n)>):
  match text:
    case "": IO.pure(Maybe<&2, Word(256n)>, None{})
    case _:
      do IO<Maybe<&2, Word(256n)>>:
        n : Word(256n) <- Bitcoin.required(Word(256n), Rules.limit(text), "Invalid saved fee cap")
        R.require(Bool.not(sol) || Maybe.is_some(&2, Int.U64, Int.U64.read(text)), "review", "storage", "Invalid saved Solana fee cap")
        return Some{n}

def saved_cap(db: U32, name: String, +sol: Bool) -> IO(Maybe<&2, Word(256n)>):
  table = Bool.pick(String, sol, "sol_plans", "evm_plans")
  do IO<Maybe<&2, Word(256n)>>:
    text : String <- R.scalar(db, "review", "SELECT CASE WHEN fee_cap IS NULL THEN '' WHEN typeof(fee_cap)='text' AND length(CAST(fee_cap AS BLOB)) BETWEEN 1 AND 78 AND instr(fee_cap,char(0))=0 THEN fee_cap ELSE '!' END FROM (SELECT *,NULL AS fee_cap FROM " ++ table ++ ") WHERE id=?", [name])
    cap(text, sol)

def details(+base: Bool, limit: Maybe<&2, Word(256n)>, +fee: Word(256n), rows: String, checks: String) -> String:
  match limit:
    case None{}: Bitcoin.details(rows, Bool.pick(String,base,"execution_maximum","maximum"), F.decimal(fee), "null", checks)
    case Some{+n}:
      errors = Ceiling.limit(Some{n}, fee, Ceiling.Fee{}, Ceiling.Above{Ceiling.Fee{}}, [])
      ok = List.is_empty(&2, Ceiling.Reason, errors)
      label = Bool.pick(String,base,"Execution fee is within the saved gas budget","Fee is within the saved cap")
      Bitcoin.details(rows, Bool.pick(String,base,"execution_maximum","maximum"), F.decimal(fee), R.quote(F.decimal(n)), checks ++ Bitcoin.wallet(label, ok))

def facts(limit: Maybe<&2, Word(256n)>, f: F.Facts, asset: String, checks: String) -> String:
  F.Facts{net, _, _, _, payments, fee} = f
  details(String.starts_with(net,"base:"),limit, fee, outputs(payments, asset, ""), checks)

def estimate(-P: Data, base: Bool, db: U32, name: String, accepted: E.Accepted<P>) -> IO(String):
  match base:
    case False{}: IO.pure(String,"")
    case True{}:
      E.Accepted{_,_,_,_,F.Facts{_,_,_,_,_,fee}} = accepted
      do IO<String>:
        report : String <- SavedFees.saved(db,name,"review",List.reverse(&2,Nat,AWord.octets(32n,fee,[])))
        return ",\"baseFeeEstimate\":" ++ report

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

def erc20(accepted: E.Accepted<T.Payment>, db: U32, profile: String, name: String, limit: Maybe<&2, Word(256n)>) -> IO(String):
  E.Accepted{T.Payment{_, _, _, _, _, contract, _, _}, _, _, _, f} = accepted
  do IO<String>:
    asset : String <- tracked(db, profile, "0x" ++ D.hex_encode(contract), False{}, name)
    return facts(limit, f, asset, Bitcoin.signed("Network, token contract and gas price"))

def native(accepted: E.Accepted<Eth.Plan>, limit: Maybe<&2, Word(256n)>) -> String:
  E.Accepted{plan, _, _, _, f} = accepted
  label = Bool.pick(String, E.deposit(plan), "HyperCore deposit address and amount precision", "Network and gas price")
  facts(limit, f, Bitcoin.native("18"), Bitcoin.signed(label))

def allowance(accepted: E.Accepted<T.Payment>, +db: U32, profile: String, +name: String) -> IO(String):
  E.Accepted{T.Payment{_,nonce,tip,price,gas,contract,spender,units},_,_,_,F.Facts{net,_,_,_,_,fee}} = accepted
  do IO<String>:
    asset : String <- tracked(db,profile,"0x" ++ D.hex_encode(contract),False{},name)
    limit : Maybe<&2,Word(256n)> <- saved_cap(db,name,False{})
    grant : String = ",\"allowance\":{\"asset\":" ++ asset ++ ",\"spender\":" ++ R.quote("0x" ++ D.hex_encode(spender)) ++
      ",\"target\":" ++ R.quote(Amount.decimal(units)) ++ ",\"nonce\":" ++ R.quote(Amount.decimal(nonce)) ++
      ",\"gas\":" ++ R.quote(Amount.decimal(gas)) ++ ",\"priority\":" ++ R.quote(Amount.decimal(tip)) ++ ",\"price\":" ++ R.quote(Amount.decimal(price)) ++ "}"
    return grant ++ details(String.starts_with(net,"base:"),limit,fee,"",Bitcoin.signed("Allowance, spender, contract and gas price"))

def evm(grant: Bool, token: Bool, +db: U32, profile: String, +name: String, +net: Eth.Network, signer: String, raw: D.Octets) -> IO(String):
  match grant token:
    case True{} _:
      do IO<String>:
        +accepted : E.Accepted<T.Payment> <- accept(E.Accepted<T.Payment>,Grant.decide(raw,net,signer))
        extra : String <- estimate(T.Payment,Eth.rollup(net),db,name,accepted)
        body : String <- allowance(accepted,db,profile,name)
        return extra ++ body
    case False{} True{}:
      do IO<String>:
        +accepted : E.Accepted<T.Payment> <- accept(E.Accepted<T.Payment>, E.decide_token(raw, net, signer))
        extra : String <- estimate(T.Payment,Eth.rollup(net),db,name,accepted)
        limit : Maybe<&2, Word(256n)> <- saved_cap(db, name, False{})
        body : String <- erc20(accepted, db, profile, name, limit)
        return extra ++ body
    case False{} False{}:
      do IO<String>:
        +accepted : E.Accepted<Eth.Plan> <- accept(E.Accepted<Eth.Plan>, E.decide(raw, net, signer, Deposit.scale()))
        extra : String <- estimate(Eth.Plan,Eth.rollup(net),db,name,accepted)
        limit : Maybe<&2, Word(256n)> <- saved_cap(db, name, False{})
        return extra ++ native(accepted, limit)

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
    case S.NativeLines{_, _, _}: IO.pure(String, Bitcoin.native("9"))
    case S.TokenLines{Token.Checked{_, _, _, mint, _, _, _, decimals}}: tracked(db, profile, M.address(mint), True{}, Nat.show(decimals))

def sol_facts(accepted: S.Accepted, +db: U32, profile: String, ok: Bool, name: String) -> IO(String):
  S.Accepted{_, f, review, _} = accepted
  do IO<String>:
    asset : String <- sol_asset(review, db, profile)
    limit : Maybe<&2, Word(256n)> <- saved_cap(db, name, True{})
    return facts(limit, f, asset, Bitcoin.wallet("Recent blockhash matches the plan", ok) ++ Bitcoin.signed("Payer and transfer instructions"))

def sol(packet: S.Input, db: U32, profile: String, signer: String, network: String, hash: String, name: String) -> IO(String):
  S.Packet{token, +msg} = packet
  do IO<String>:
    +payer : D.Octets <- Bitcoin.required(D.Octets, Address.decode(signer), "Invalid payer")
    keys : S.Accounts <- accounts(token, msg, payer)
    accepted : S.Accepted <- accept(S.Accepted, S.decide(keys, "sol:" ++ network, msg, payer))
    sol_facts(accepted, db, profile, String.eq(M.recent_hash(msg), hash), name)

def spot(accepted: Spot.Accepted, main: Bool) -> String:
  Spot.Accepted{_, f, _} = accepted
  asset = "{\"kind\":\"token\",\"name\":\"HYPE\",\"id\":" ++ R.quote(Hyper.token(main)) ++ ",\"decimals\":8}"
  facts(None{}, f, asset, Bitcoin.signed("HyperCore spot transfer and network"))

def vault_details(saved: Vault.Saved, +net: Eth.Network, +db: U32, +name: String) -> IO(String):
  Vault.Saved{Vault.Pins{+owner,+v,+a,preview},+request} = saved
  V.Request{terms,fee} = request
  do IO<String>:
    limit : Maybe<&2,Word(256n)> <- saved_cap(db,name,False{})
    report : String <- estimate(V.Request,Eth.rollup(net),db,name,V.review(Vault.address(owner),net,owner,v,a,request))
    lines : String = String.join(V.lines(net,owner,v,a,terms),"\n") ++ "\nPreparation estimate (output base units): " ++ Amount.decimal(preview)
    return ",\"vault\":" ++ R.quote(lines) ++ report ++ details(Eth.rollup(net),limit,fee,"",Bitcoin.signed("Vault, exact input, receiver and gas terms"))

def vault(db: U32, plan: I.Plan, meta: String) -> IO(String):
  I.Plan{+chain,+network,signer,name,text} = plan
  do IO<String>:
    net : Eth.Network <- Bitcoin.required(Eth.Network,Eth.lookup(chain ++ ":" ++ network),"Invalid EVM profile")
    saved : Vault.Saved <- Bitcoin.required(Vault.Saved,Vault.saved(chain ++ ":" ++ network,signer,text,meta),"Invalid saved vault request")
    vault_details(saved,net,db,name)

def swap_details(accepted: Swap.Swap, owner: D.Octets, limit: Maybe<&2,Word(256n)>) -> String:
  Swap.Swap{terms,fee} = accepted
  ",\"swap\":" ++ R.quote(String.join(Swap.lines(owner,terms),"\n")) ++ details(False{},limit,fee,"",Bitcoin.signed("Swap terms, recipient and gas price"))

def swap(db: U32, plan: I.Plan) -> IO(String):
  I.Plan{chain,network,+signer,name,text} = plan
  do IO<String>:
    +accepted : Swap.Swap <- Bitcoin.required(Swap.Swap, Swap.saved(chain ++ ":" ++ network,signer,text), "Invalid saved swap")
    owner : D.Octets <- Bitcoin.required(D.Octets,D.hex(String.drop(signer,2n)),"Invalid recipient")
    limit : Maybe<&2,Word(256n)> <- saved_cap(db,name,False{})
    return swap_details(accepted,owner,limit)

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
      +grant = String.starts_with(text, "approve:0x")
      do IO<String>:
        +net : Eth.Network <- Bitcoin.required(Eth.Network, Eth.lookup(chain ++ ":" ++ network), "Invalid EVM profile")
        R.require(grant || token || String.starts_with(text, "0x"), "review", "storage", "Invalid saved EVM payment")
        R.require(Nat.is_le(String.length(text), Bool.pick(Nat, grant, 392n, Bool.pick(Nat, token, 390n, 354n))), "review", "storage", "Oversize EVM request")
        offset : Nat = Bool.pick(Nat,grant,10n,Bool.pick(Nat,token,8n,2n))
        raw : D.Octets <- Bitcoin.required(D.Octets, D.hex(String.drop(text, offset)), "Invalid transaction hex")
        evm(grant, token, db, profile, name, net, signer, raw)
    case _ _ _:
      I.Plan{_, network, signer, name, text} = plan
      do IO<String>:
        packet : S.Input <- accept(S.Input, S.packet(text))
        sol(packet, db, profile, signer, network, hash, name)

def render(saved: Plan.Saved, +db: U32) -> IO(String):
  Plan.Saved{+family, +profile, +state, +plan, path, +hash, identity} = saved
  I.Plan{+chain, +network, +address, name, +payload} = plan
  valid = Maybe.is_some(&2, A.Account, A.inspect(chain, network, address)) || (String.eq(chain, "btc") && A.script_hash(network, address))
  do IO<String>:
    R.require(Bool.not(String.starts_with(payload,"nonce:")), "review", "unsupported", "Use the command line to review and send durable Solana plans")
    R.require(valid, "review", "storage", "Invalid saved account or network")
    details : String <- Bool.pick(Unit -> IO(String),String.eq(family,"evm") && String.starts_with(payload,"vault:0x"),_ => vault(db,plan,hash),
      _ => Bool.pick(Unit -> IO(String),String.eq(family,"evm") && String.starts_with(payload,"swap:0x"),_ => swap(db,plan),_ => decode(String.eq(family, "hypercore"), String.eq(family, "bitcoin"), String.eq(family, "evm"), db, profile, plan, hash, path))(Unit{}))(Unit{})
    repeat : Bool = String.eq(state, "missing") || (String.eq(family, "bitcoin") && String.eq(state, "attempting"))
    status : String = Bool.pick(String, repeat, Bitcoin.check("Only retry the same signed payment", "wallet", "unknown"), Bitcoin.wallet("Plan is still unsigned", String.eq(state, "prepared")))
    return "{\"identity\":" ++ R.quote(identity) ++ ",\"chain\":" ++ R.quote(chain) ++ ",\"network\":" ++ R.quote(network) ++ ",\"profile\":" ++ R.quote(profile) ++ ",\"name\":" ++ R.quote(name) ++ ",\"state\":" ++ R.quote(state) ++ details ++ status ++ "]}"

def review(+db: U32, id: String) -> IO(String):
  do IO<String>:
    saved : Plan.Saved <- Plan.load(db, "review", id)
    render(saved, db)

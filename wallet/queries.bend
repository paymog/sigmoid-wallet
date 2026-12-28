import Base

def evm_id() -> String:
  "CASE chain||':'||network WHEN 'base:mainnet' THEN 'base:8453' WHEN 'base:sepolia' THEN 'base:84532' WHEN 'eth:mainnet' THEN 'evm:1' WHEN 'eth:sepolia' THEN 'evm:11155111' WHEN 'hype:mainnet' THEN 'evm:999' WHEN 'hype:testnet' THEN 'evm:998' END"

def profiles(scope: String) -> String:
  "SELECT json_object('profiles',json_group_array(json_object('name',name,'chain',chain,'network',network," ++
  "'address',address,'path',path,'selected',json(chosen),'asset',CASE chain WHEN 'btc' THEN 'btc:'||network " ++
  "WHEN 'sol' THEN 'sol:'||network||':native' ELSE " ++ evm_id() ++ "||':native' END))) " ++
  "FROM (SELECT p.*,CASE WHEN s.name IS NULL THEN 'false' ELSE 'true' END AS chosen " ++
  "FROM profiles p LEFT JOIN selected s USING(chain,network,name) " ++ scope ++ " ORDER BY p.name)"

# SQLite keeps the first column name and suffixes duplicates, so old rows alone use the fallback.
def saved(table: String) -> String:
  "(SELECT *,NULL AS refreshed_at,NULL AS slot FROM " ++ table ++ ") AS saved"

def fields() -> String:
  "'name',name,'chain',chain,'network',network,'refreshed_at',CAST(saved.refreshed_at AS TEXT),'asset',"

def bitcoin() -> String:
  fields() ++ "'btc:'||network,'observation',json_object('hash',tip),'complete',json('true'),'reason',NULL,"

def addresses(+saved: Bool) -> String:
  legacy = Bool.pick(String, saved, "receive_legacy", "cursors")
  rows = Bool.pick(String, saved, " UNION ALL SELECT position,address FROM receive_addresses JOIN account USING(xpub,network)", "")
  "WITH RECURSIVE account(xpub,network) AS (SELECT CASE WHEN substr(receive,1,4)='wsh(' THEN address " ++
  "ELSE substr(receive,instr(receive,']')+1,111) END,network FROM profiles JOIN descriptors USING(name) WHERE name=?), " ++
  "older(i) AS (SELECT external-1 FROM " ++ legacy ++ " JOIN account USING(xpub) WHERE external>0 UNION ALL SELECT i-1 FROM older WHERE i>0) " ++
  "SELECT json_object('addresses',json_group_array(json_object('index',CAST(i AS TEXT),'address',address))) " ++
  "FROM (SELECT i,NULL AS address FROM older" ++ rows ++ " ORDER BY 1 DESC)"

def tracking() -> String:
  "'txid',txid,'depth',CAST(depth AS TEXT),'rival',nullif(rival,'')," ++
  "'state',CASE WHEN depth>0 THEN 'mined' WHEN coalesce(rival,'')<>'' THEN CASE WHEN confirmed THEN 'conflicted' ELSE 'replaced' END " ++
  "WHEN prior THEN 'detached' WHEN pool THEN 'pending' ELSE 'missing' END,'in_pool',json(CASE WHEN pool THEN 'true' ELSE 'false' END)"

def status() -> String:
  "SELECT json_object(" ++ bitcoin() ++ tracking() ++ ") " ++
  "FROM profiles JOIN " ++ saved("checkpoints") ++ " USING(name) JOIN tracked USING(name) WHERE name=?1 AND chain='btc' AND txid=?2"

def ledger(frozen: Bool) -> String:
  lock = Bool.pick(String, frozen, "WHEN EXISTS(SELECT 1 FROM frozen f WHERE f.name=l.name AND f.point=l.txid||':'||l.vout) THEN 'frozen' ", "")
  "WITH snapshot AS (SELECT l.*,CASE WHEN status<>'confirmed' THEN status " ++ lock ++ "WHEN r.plan IS NOT NULL THEN 'reserved' ELSE status END AS kind FROM ledger l JOIN profiles p USING(name) LEFT JOIN reservations r ON r.network=p.network AND r.txid=l.txid AND r.vout=l.vout WHERE l.name=?1) "

def snapshot(balance: Bool, +other: String) -> String:
  match balance:
    case True{}:
      "SELECT CASE WHEN total BETWEEN 0 AND 2100000000000000 THEN json_object(" ++ bitcoin() ++ "'spendable',CAST(total AS TEXT)) ELSE 'overflow' END FROM profiles JOIN " ++ saved("checkpoints") ++ " USING(name) CROSS JOIN (SELECT coalesce(sum(sats),0) total FROM snapshot WHERE kind='confirmed') WHERE name=?1 AND chain='btc'"
    case False{}:
      filter = Bool.pick(String, String.eq(other, "utxos"), " WHERE spender IS NULL", "")
      pending = Bool.pick(String, String.eq(other, "history"), "'unsettled',(SELECT json_group_array(json_object(" ++ tracking() ++ ")) FROM (SELECT * FROM tracked WHERE name=?1 AND depth<=0 ORDER BY txid)),", "")
      "SELECT json_object(" ++ bitcoin() ++ pending ++ "'outputs',(SELECT json_group_array(json_object('txid',txid,'vout',CAST(vout AS TEXT)," ++
      "'sats',CAST(sats AS TEXT),'address',address,'depth',CAST(depth AS TEXT),'state',kind,'spender',spender)) FROM (SELECT * FROM snapshot" ++
      filter ++ " ORDER BY depth DESC,txid,vout))) FROM profiles JOIN " ++ saved("checkpoints") ++ " USING(name) WHERE name=?1 AND chain='btc'"

def btc(+command: String) -> String:
  snapshot(String.eq(command,"balance"), command)

def coverage(reason: String) -> String:
  "'complete',json(CASE coverage WHEN 'complete' THEN 'true' ELSE 'false' END),'reason',CASE WHEN coverage IS NOT 'complete' THEN '" ++ reason ++ "' END,"

def evm() -> String:
  "SELECT json_object(" ++ fields() ++ evm_id() ++ "||':native','observation',json_object('hash',tip," ++
  "'height',(SELECT CAST(height AS TEXT) FROM evm_blocks WHERE name=?1 AND hash=tip))," ++
  "'genesis',genesis,'balance',balance,'pending_nonce',nonce,'base_fee',base," ++ coverage("Genesis not reached") ++
  "'history',(SELECT json_group_array(json_object('height',CAST(height AS TEXT),'txid',txid,'sender',sender,'recipient',recipient,'wei',wei)) " ++
  "FROM (SELECT * FROM evm_transfers WHERE name=?1 ORDER BY height,idx))) FROM profiles JOIN " ++ saved("evm_accounts") ++ " USING(name) WHERE name=?1"

def token() -> String:
  "'complete',json('false'),'reason','Token history not recorded','id',id,'balance',units,'decimals',nullif(scale,'-'),"

def erc20() -> String:
  "SELECT json_object(" ++ fields() ++ evm_id() ++ "||':erc20:'||lower(substr(contract,3))," ++ token() ++ "'contract',contract,'genesis',genesis,'observation',json_object('hash',block)) AS item FROM profiles JOIN " ++ saved("erc20") ++ " USING(name) JOIN evm_accounts USING(name,genesis) WHERE name=?1 AND domain=chain||':'||network"

def allowances() -> String:
  "SELECT a.domain,a.genesis,a.contract,a.owner,a.block,chain||':'||network,e.genesis,t.contract,lower(p.address),e.tip," ++
  "json_object('name',a.name,'chain',chain,'network',network,'domain',a.domain,'genesis',a.genesis,'id',a.id," ++
  "'asset'," ++ evm_id() ++ "||':erc20:'||lower(substr(a.contract,3)),'contract',a.contract,'owner',a.owner,'spender',a.spender," ++
  "'amount',a.units,'unlimited',json(CASE WHEN a.units='115792089237316195423570985008687907853269984665640564039457584007913129639935' THEN 'true' ELSE 'false' END)," ++
  "'observation',json_object('hash',a.block,'lower_bound',json(CASE chain WHEN 'hype' THEN 'true' ELSE 'false' END))," ++
  "'refreshed_at',CAST(a.refreshed_at AS TEXT)) FROM erc20_allowances a JOIN profiles p USING(name) JOIN evm_accounts e USING(name) " ++
  "JOIN erc20 t USING(name,id) WHERE a.name=? AND t.domain=a.domain AND t.genesis=a.genesis ORDER BY a.id DESC,a.spender DESC"

def sol() -> String:
  "SELECT json_object(" ++ fields() ++ "'sol:'||network||':native','slot',saved.slot,'observation',json_object('blockhash',hash,'last_valid_height',expiry),'balance',balance," ++
  coverage("Pruned ledger or signature limit reached") ++
  "'history',(SELECT json_group_array(json_object('slot',CAST(slot AS TEXT),'signature',signature,'status',status)) " ++
  "FROM (SELECT * FROM sol_history WHERE name=?1 ORDER BY idx))) FROM profiles JOIN " ++ saved("sol_accounts") ++ " USING(name) WHERE name=?1 AND chain='sol'"

def nonce() -> String:
  "SELECT json_object(" ++ fields() ++ "'sol:'||network||':native','id',id,'account',account,'authority',authority,'payer',address," ++
  "'slot',slot,'observation',json_object('nonce',nonce,'lamports_per_signature',lamports_per_signature)) FROM profiles JOIN sol_nonces AS saved USING(name,network) WHERE name=?1 AND id=?2 AND chain='sol' AND authority=address"

def spl() -> String:
  "SELECT json_object(" ++ fields() ++ "'sol:'||network||':spl:'||mint," ++ token() ++ "'mint',mint,'account',account,'slot',saved.slot,'observation',NULL) AS item FROM profiles JOIN " ++ saved("spl") ++ " USING(name,network) WHERE name=?1 AND chain='sol'"

def tokens(query: String) -> String:
  "SELECT json_object('tokens',json_group_array(json(item))) FROM (" ++ query ++ " ORDER BY id)"

# Convert spot decimals by shifting digits, without SQLite floating-point arithmetic.
def hyper() -> String:
  "WITH transfers AS (SELECT *,substr(amount||'.',1,instr(amount||'.','.')-1) whole,CASE WHEN instr(amount,'.') THEN substr(amount,instr(amount,'.')+1) ELSE '' END fraction FROM hyper_history WHERE name=?1 ORDER BY time DESC,hash) " ++
  "SELECT CASE WHEN EXISTS(SELECT 1 FROM transfers WHERE whole IS NULL OR whole='' OR whole GLOB '*[^0-9]*' OR fraction GLOB '*[^0-9]*' OR length(fraction)>8) THEN 'invalid' ELSE json_object(" ++ fields() ++ "'hype:'||network||':spot:'||substr(token,8),'observation',NULL,'available',units,'escrow',escrow," ++ coverage("Nonzero start time or transfer limit reached") ++
  "'history',(SELECT json_group_array(json_object('time',CAST(time AS TEXT),'hash',hash,'sender',sender,'destination',destination," ++
  "'amount',coalesce(nullif(ltrim(whole||substr(fraction||'00000000',1,8),'0'),''),'0'))) FROM transfers)) END " ++
  "FROM profiles JOIN " ++ saved("hyper_snapshots") ++ " USING(name) WHERE name=?1 AND chain='hype'"

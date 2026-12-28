use super::*;

pub const UNLIMITED: &str =
    "115792089237316195423570985008687907853269984665640564039457584007913129639935";
const COVERAGE: &str = "Only spenders you asked about are shown.";

pub(super) fn units256(s: &str) -> bool {
    !s.is_empty()
        && (s.len(), s) <= (UNLIMITED.len(), UNLIMITED)
        && (s == "0" || !s.starts_with('0'))
        && s.bytes().all(|b| b.is_ascii_digit())
}

pub fn valid_spender(s: &str) -> bool {
    s.strip_prefix("0x").is_some_and(|a| {
        a.len() == 40 && a.bytes().all(|b| b.is_ascii_hexdigit()) && a.bytes().any(|b| b != b'0')
    })
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Saved {
    complete: bool,
    reason: String,
    allowances: Vec<Allowance>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Block {
    hash: String,
    lower_bound: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Allowance {
    name: String,
    chain: String,
    network: String,
    domain: String,
    genesis: String,
    id: String,
    asset: String,
    contract: String,
    owner: String,
    pub spender: String,
    pub amount: String,
    pub unlimited: bool,
    observation: Block,
    pub refreshed_at: String,
    pub stale: bool,
}

impl Backend {
    pub fn allowances(
        &self,
        db: &Path,
        p: &Profile,
        account: &Account,
        index: usize,
        check: Option<(String, String)>,
    ) -> Result<Vec<Allowance>, Error> {
        let invalid = || {
            Error::Contract(
                "The saved allowance does not match the account or token. Reload the wallet."
                    .into(),
            )
        };
        let snapshot = account.snapshot.as_ref().ok_or_else(invalid)?;
        let tip = &snapshot
            .record
            .observation
            .as_ref()
            .ok_or_else(invalid)?
            .hash;
        let token = &account.tokens[index];
        let output = if let Some((port, spender)) = &check {
            if !valid_spender(spender) {
                return Err(Error::Write(
                    "Enter a nonzero spender address: 0x followed by 40 hexadecimal digits.".into(),
                ));
            }
            if !self.profiles(db)?.contains(p) {
                return Err(invalid());
            }
            let mut cmd = Command::new(&self.wallet);
            cmd.arg("--db").arg(database(db)?).args([
                "evm-allowance",
                &p.name,
                port,
                &token.id,
                &token.contract,
                spender,
            ]);
            let result = run(cmd, Wait::Deadline(Duration::from_secs(60)))?;
            if !result.status.success() {
                return Err(match first_message(&result.stderr).as_str() {
                    "Missing or invalid RPC response" => Error::Write(
                        "No valid reply from the local node. Check the port and the node.".into(),
                    ),
                    _ => write_error(&result.stderr),
                });
            }
            Some(result.stdout)
        } else {
            None
        };
        let mut saved: Saved = self.query(db, Query::Allowances, Some(&p.name))?;
        if saved.complete || saved.reason != COVERAGE {
            return Err(invalid());
        }
        let domain = format!("{}:{}", p.chain, p.network);
        let mut seen = std::collections::HashSet::new();
        for a in &saved.allowances {
            if a.name != p.name
                || a.chain != p.chain
                || a.network != p.network
                || a.domain != domain
                || !a.owner.eq_ignore_ascii_case(&p.address)
                || Some(&a.genesis) != snapshot.genesis.as_ref()
                || !trusted_block(&a.observation.hash)
                || a.observation.lower_bound != (p.chain == "hype")
                || a.stale != (&a.observation.hash != tip)
                || !valid_spender(&a.spender)
                || a.spender.bytes().any(|b| b.is_ascii_uppercase())
                || !seen.insert((&a.id, &a.spender))
                || !units256(&a.amount)
                || a.unlimited != (a.amount == UNLIMITED)
                || a.refreshed_at.parse::<u64>().is_err()
                || !account
                    .tokens
                    .iter()
                    .any(|t| t.id == a.id && t.contract == a.contract && t.record.asset == a.asset)
            {
                return Err(invalid());
            }
        }
        saved.allowances.retain(|a| a.id == token.id);
        if let (Some((_, spender)), Some(stdout)) = (check, output) {
            let a = saved
                .allowances
                .iter()
                .find(|a| a.spender.eq_ignore_ascii_case(&spender) && !a.stale)
                .ok_or_else(invalid)?;
            let at = if a.observation.lower_bound {
                " read at or after"
            } else {
                ""
            };
            let expected = format!(
                "{domain} {} owner: {} spender: {} base units: {}{at} block: {tip}\n{COVERAGE}\n",
                a.contract, a.owner, a.spender, a.amount
            );
            if stdout != expected.as_bytes() {
                return Err(invalid());
            }
        }
        Ok(saved.allowances)
    }
}

#[test]
fn allowance_reply_rejects_ambiguous_and_invalid_amounts() {
    for n in [
        "",
        "01",
        "-1",
        "+1",
        "1.0",
        "0x1",
        "115792089237316195423570985008687907853269984665640564039457584007913129639936",
    ] {
        assert!(!units256(n), "{n}");
    }
    for json in [
        r#"{"version":1,"ok":true,"command":"evm-allowances","result":{"complete":false,"reason":"Only spenders you asked about are shown.","allowances":[]},"extra":true}"#,
        r#"{"version":1,"ok":true,"command":"evm-allowances","result":{"complete":false,"reason":"Only spenders you asked about are shown.","allowances":[],"extra":true}}"#,
    ] {
        assert!(decode::<Saved>(true, json.as_bytes(), "evm-allowances").is_err());
    }
}

use super::*;
use base64::{Engine as _, engine::general_purpose::STANDARD};
use std::{collections::BTreeMap, sync::LazyLock};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Bitcoin,
    Native,
    Erc20,
    Revoke,
    Deposit,
    Sol,
    Spl,
    Spot,
}

#[derive(Deserialize)]
struct Mode {
    chain: String,
    kind: String,
    networks: Vec<String>,
    operations: BTreeMap<String, String>,
}
#[derive(Deserialize)]
struct Catalog {
    modes: BTreeMap<String, Mode>,
}
static CATALOG: LazyLock<Catalog> = LazyLock::new(|| {
    serde_json::from_str(include_str!("../../../capabilities.json"))
        .expect("checked capability catalog")
});

impl Profile {
    pub(super) fn fee_limit(&self) -> &'static str {
        if self.chain == "base" {
            "Maximum execution fee"
        } else {
            "Maximum total fee"
        }
    }

    fn catalog_chain(&self, family: Family) -> Option<&'static str> {
        match (self.chain.as_str(), family) {
            ("btc", Family::Bitcoin) => Some("bitcoin"),
            ("eth", Family::Evm) => Some("ethereum"),
            ("base", Family::Evm) => Some("base"),
            ("hype", Family::Evm) => Some("hyperevm"),
            ("hype", Family::Core) => Some("hypercore"),
            ("sol", Family::Solana) => Some("solana"),
            _ => None,
        }
    }

    pub(super) fn can_send(&self) -> bool {
        let Some(chain) = self.catalog_chain(self.family()) else {
            return false;
        };
        CATALOG.modes.values().any(|m| {
            m.chain == chain
                && m.networks.contains(&self.network)
                && m.operations.contains_key("submit")
        })
    }
}

impl Kind {
    fn command(self) -> &'static str {
        match self {
            Self::Bitcoin => "prepare",
            Self::Native => "evm-prepare",
            Self::Erc20 => "evm-token-prepare",
            Self::Revoke => "evm-approve",
            Self::Deposit => "hyper-deposit",
            Self::Sol => "sol-prepare",
            Self::Spl => "sol-token-prepare",
            Self::Spot => "hyper-prepare",
        }
    }
    pub fn supported(self, p: &Profile, family: Family) -> bool {
        let Some(chain) = p.catalog_chain(family) else {
            return false;
        };
        let kind = match self {
            Self::Bitcoin => match p.path.split('/').nth(1) {
                Some("84'") => "bip84",
                Some("86'") => "bip86",
                Some("48'") => "multisig",
                _ => return false,
            },
            Self::Native | Self::Sol | Self::Deposit => "native",
            Self::Erc20 | Self::Revoke => "erc20",
            Self::Spl => "spl",
            Self::Spot => "spot",
        };
        let operation = match self {
            Self::Deposit => "deposit",
            Self::Revoke => "approve",
            _ => "prepare",
        };
        CATALOG.modes.values().any(|m| {
            m.chain == chain
                && m.kind == kind
                && m.networks.contains(&p.network)
                && m.operations
                    .get(operation)
                    .is_some_and(|c| c == self.command())
        })
    }
}

pub struct Coin {
    pub point: String,
    pub sats: String,
    pub state: String,
}

pub(super) fn outpoint(s: &str) -> bool {
    s.split_once(':').is_some_and(|(tx, n)| {
        tx.len() == 64
            && tx
                .bytes()
                .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
            && n.parse::<u32>().is_ok_and(|i| i.to_string() == n)
    })
}

pub struct Prepare {
    pub kind: Kind,
    pub plan: String,
    pub port: String,
    pub recipients: Vec<(String, String)>,
    pub cap: String,
    pub details: Details,
}
pub enum Details {
    Bitcoin {
        cookie: PathBuf,
        rate: String,
        only: Vec<String>,
    },
    Evm {
        priority: String,
        price: String,
        token: Option<TokenId>,
    },
    Solana {
        blockhash: String,
        token: Option<TokenId>,
    },
    Spot,
}
#[derive(PartialEq, Eq)]
pub struct TokenId {
    pub id: String,
    pub asset: String,
    pub scale: String,
    pub contract: String,
}
impl Token {
    pub fn identity(&self) -> Option<TokenId> {
        let scale = self.decimals.as_ref()?;
        scale.parse::<u8>().ok()?;
        Some(self.saved_id())
    }

    pub fn saved_id(&self) -> TokenId {
        TokenId {
            id: self.id.clone(),
            asset: self.record.asset.clone(),
            scale: self.decimals.clone().unwrap_or_else(|| "-".into()),
            contract: self.contract.clone(),
        }
    }
}
impl Kind {
    fn valid_reply(self, text: &str, network: &str, to: &str, amount: &str) -> bool {
        match self {
            Self::Revoke => false,
            Self::Bitcoin => {
                text.len() <= 4_000_000
                    && STANDARD.decode(text).is_ok_and(|b| {
                        b.len() > 60 && b.starts_with(b"psbt\xff\x01\x00") && b.last() == Some(&0)
                    })
            }
            Self::Sol | Self::Spl => {
                let Some(encoded) = text.strip_prefix(if self == Self::Spl { "spl:" } else { "" })
                else {
                    return false;
                };
                encoded.len() <= 1644
                    && STANDARD.decode(encoded).is_ok_and(|b| {
                        b.len() > 160 && b[0] == 1 && b[1..65] == [0; 64] && b[65] == 1
                    })
            }
            Self::Native | Self::Deposit | Self::Erc20 => {
                let prefix = if self == Self::Erc20 {
                    "erc20:0x02"
                } else {
                    "0x02"
                };
                text.strip_prefix(prefix).is_some_and(|s| {
                    (60..=1024).contains(&s.len())
                        && s.len() % 2 == 0
                        && s.bytes().all(|b| b.is_ascii_hexdigit())
                        && s.ends_with("c0")
                })
            }
            Self::Spot => {
                text.len() <= 1024
                    && serde_json::from_str::<serde_json::Value>(text).is_ok_and(|v| {
                        v["type"] == "spotSend"
                            && v["destination"] == to
                            && v["amount"] == amount
                            && v["hyperliquidChain"]
                                == if network == "mainnet" {
                                    "Mainnet"
                                } else {
                                    "Testnet"
                                }
                            && v["time"].as_u64().is_some_and(|t| t > 0)
                            && v.get("signature").is_none()
                    })
            }
        }
    }
}

fn line(bytes: &[u8]) -> Option<&str> {
    std::str::from_utf8(bytes)
        .ok()?
        .strip_suffix('\n')
        .filter(|s| !s.is_empty() && !s.chars().any(char::is_control))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Approval {
    plan: String,
    payload: String,
    #[serde(rename = "baseFeeEstimate")]
    base_fee: Option<BaseFee>,
}

impl Backend {
    pub(super) fn units(
        &self,
        field: &str,
        kind: &str,
        scale: &str,
        text: &str,
    ) -> Result<String, Error> {
        let mut cmd = Command::new(&self.wallet);
        cmd.args(["units", kind, scale, text]);
        let result = run(cmd, Wait::Deadline(self.timeout))?;
        if !result.status.success() {
            return Err(Error::Write(format!(
                "{field}: {}",
                write_error(&result.stderr)
            )));
        }
        line(&result.stdout)
            .filter(|s| match kind {
                "evm" => s.strip_prefix("0x").is_some_and(|v| {
                    (1..=64).contains(&v.len()) && v.bytes().all(|b| b.is_ascii_hexdigit())
                }),
                _ => s.parse::<u64>().is_ok(),
            })
            .map(str::to_owned)
            .ok_or_else(|| Error::Contract("Invalid amount from wallet.".into()))
    }

    pub fn freeze(&self, db: &Path, p: &Profile, coin: &Coin) -> Result<(), Error> {
        let action = match coin.state.as_str() {
            "confirmed" => "freeze",
            "frozen" => "unfreeze",
            _ => return Err(Error::Write("This output is unavailable.".into())),
        };
        let mut cmd = Command::new(&self.wallet);
        cmd.arg("--db")
            .arg(database(db)?)
            .args([action, &p.name, &coin.point]);
        let result = run(cmd, Wait::Outpoints(self.timeout, 4))?;
        if !result.status.success() || !result.stdout.is_empty() {
            return Err(write_error(&result.stderr));
        }
        Ok(())
    }

    fn check_token(
        &self,
        db: &Path,
        p: &Profile,
        family: Family,
        token: &TokenId,
    ) -> Result<(), Error> {
        let account = self.account(db, p, family)?;
        let mut found = account.tokens.iter().filter(|t| t.id == token.id);
        if found.next().map(Token::saved_id).as_ref() != Some(token) || found.next().is_some() {
            return Err(Error::Write(
                "Token has changed or its name is ambiguous. Reload the wallet.".into(),
            ));
        }
        Ok(())
    }

    pub(super) fn unused(&self, db: &Path, plan: &str) -> Result<(), Error> {
        match self.query::<serde_json::Value>(db, Query::Plan, Some(plan)) {
            Err(Error::Refused { code, .. }) if code == "no_plan" => Ok(()),
            Ok(_) => Err(Error::Write("That plan name is already in use.".into())),
            Err(e) => Err(e),
        }
    }

    pub fn prepare(
        &self,
        db: &Path,
        p: &Profile,
        family: Family,
        request: Prepare,
    ) -> Result<String, Error> {
        let Prepare {
            kind,
            plan,
            port,
            recipients,
            cap,
            details,
        } = request;
        let invalid = || Error::Write("Check the payment type, recipient and network.".into());
        if !kind.supported(p, family)
            || recipients.is_empty()
            || (kind != Kind::Bitcoin && recipients.len() != 1)
        {
            return Err(invalid());
        }
        if !self.profiles(db)?.contains(p) {
            return Err(Error::Write(
                "The account changed. Reload the wallet.".into(),
            ));
        }
        self.unused(db, &plan)?;
        let mut cmd = Command::new(&self.wallet);
        cmd.arg("--db")
            .arg(database(db)?)
            .args([kind.command(), &p.name]);
        let mut wait = Wait::Deadline(Duration::from_secs(60));
        let (to, amount) = &recipients[0];
        if kind != Kind::Bitcoin {
            cmd.args([&port, &plan]);
        }
        let mut revoke = None;
        match details {
            Details::Bitcoin { cookie, rate, only } if kind == Kind::Bitcoin => {
                cmd.args(["--network", &p.network, "--port", &port, "--cookie"])
                    .arg(cookie)
                    .args([&plan, "--rate", &rate, &cap]);
                if !only.is_empty() {
                    cmd.arg("--only");
                    wait = Wait::Outpoints(Duration::from_secs(60), cmd.get_args().len());
                    cmd.arg(only.join(","));
                }
                for (address, value) in &recipients {
                    if address.starts_with('-') {
                        return Err(invalid());
                    }
                    cmd.args([address, value]);
                }
            }
            Details::Evm {
                priority,
                price,
                token,
            } => {
                match (kind, &token) {
                    (Kind::Revoke, Some(t)) if amount == "0" && valid_spender(to) => {
                        self.check_token(db, p, family, t)?;
                        cmd.args([&t.id, &t.contract, to, "0"]);
                        revoke = Some(t.contract.clone());
                    }
                    (Kind::Erc20, Some(t)) => {
                        self.check_token(db, p, family, t)?;
                        cmd.args([&t.id, to])
                            .arg(self.units("Amount", "evm", &t.scale, amount)?);
                    }
                    (Kind::Native, None) => {
                        cmd.arg(to).arg(self.units("Amount", "evm", "18", amount)?);
                    }
                    (Kind::Deposit, None) => {
                        cmd.arg(self.units("Amount", "evm", "18", amount)?);
                    }
                    _ => return Err(invalid()),
                }
                cmd.arg(self.units("Priority", "evm", "9", &priority)?)
                    .arg(self.units("Maximum price", "evm", "9", &price)?)
                    .arg(self.units(p.fee_limit(), "evm", "18", &cap)?);
            }
            Details::Solana { blockhash, token } => {
                if blockhash.starts_with("nonce:") {
                    return Err(Error::Write(
                        "Use the command line for durable Solana payments.".into(),
                    ));
                }
                let scale = match (kind, &token) {
                    (Kind::Spl, Some(t)) => {
                        self.check_token(db, p, family, t)?;
                        cmd.arg(&t.id);
                        t.scale.as_str()
                    }
                    (Kind::Sol, None) => "9",
                    _ => return Err(invalid()),
                };
                cmd.arg(to)
                    .arg(self.units("Amount", "sol", scale, amount)?)
                    .arg(self.units("Maximum fee including rent", "sol", "9", &cap)?)
                    .arg(blockhash);
            }
            Details::Spot if kind == Kind::Spot && cap == "0" => {
                cmd.args([to, amount]);
            }
            _ => return Err(invalid()),
        }
        let lost = || {
            Error::Write(
                "Could not verify the saved plan. Check the wallet before trying again.".into(),
            )
        };
        let result = run(cmd, wait).map_err(|e| match e {
            Error::Write(_) => e,
            _ => lost(),
        })?;
        if !result.status.success() {
            return Err(
                if result.status.code().is_none() || result.stderr.is_empty() {
                    lost()
                } else {
                    write_error(&result.stderr)
                },
            );
        }
        if let Some(contract) = revoke {
            let reply: Approval =
                decode(true, &result.stdout, kind.command()).map_err(|_| lost())?;
            let review = self.review(db, p, &plan, None, None).map_err(|_| lost())?;
            let change = review.facts.allowance.as_ref().ok_or_else(lost)?;
            if reply.plan != plan
                || reply.base_fee != review.facts.base_fee
                || change.spender != *to
                || change.target != "0"
                || change.asset.id.as_ref() != Some(&contract)
                || self
                    .current(db, &review.facts.plan)
                    .map_err(|_| lost())?
                    .payload
                    != reply.payload
            {
                return Err(lost());
            }
        } else if p.chain == "base" {
            let text = std::str::from_utf8(&result.stdout).map_err(|_| lost())?;
            let mut lines = text.lines();
            let payload = lines.next().ok_or_else(lost)?;
            if !kind.valid_reply(payload, &p.network, to, amount)
                || !lines.next().is_some_and(|s| s.starts_with("Base fee estimate (wei)."))
            {
                return Err(lost());
            }
            let fee: BaseFee =
                serde_json::from_str(lines.next().ok_or_else(lost)?).map_err(|_| lost())?;
            let review = self.review(db, p, &plan, None, None).map_err(|_| lost())?;
            if lines.next().is_some()
                || review.facts.base_fee.as_ref() != Some(&fee)
                || self.current(db, &review.facts.plan).map_err(|_| lost())?.payload != payload
            {
                return Err(lost());
            }
        } else if !line(&result.stdout).is_some_and(|s| kind.valid_reply(s, &p.network, to, amount))
        {
            return Err(lost());
        }
        Ok(plan)
    }
}

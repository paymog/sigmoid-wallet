use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Family {
    Bitcoin,
    Evm,
    Solana,
    Core,
}

impl Profile {
    pub fn family(&self) -> Family {
        match self.chain.as_str() {
            "btc" => Family::Bitcoin,
            "sol" => Family::Solana,
            "hype" => Family::Core,
            _ => Family::Evm,
        }
    }
}

#[derive(Deserialize, PartialEq)]
pub struct Observation {
    pub height: Option<String>,
    #[serde(alias = "blockhash")]
    pub hash: String,
}

#[derive(Deserialize, PartialEq)]
pub struct Record {
    name: String,
    pub chain: String,
    network: String,
    pub asset: String,
    pub observation: Option<Observation>,
    pub refreshed_at: Option<String>,
    pub complete: bool,
    pub reason: Option<String>,
}

#[derive(Deserialize)]
pub struct Token {
    #[serde(flatten)]
    pub record: Record,
    pub id: String,
    pub balance: String,
    pub decimals: Option<String>,
    #[serde(alias = "mint")]
    pub contract: String,
    pub account: Option<String>,
    pub slot: Option<String>,
}

#[derive(Deserialize)]
struct Tokens {
    tokens: Vec<Token>,
}

#[derive(Deserialize)]
#[serde(untagged)]
pub enum Entry {
    Bitcoin {
        txid: String,
        vout: String,
        sats: String,
        address: String,
        depth: String,
        state: String,
        spender: Option<String>,
    },
    Evm {
        height: String,
        txid: String,
        sender: String,
        recipient: Option<String>,
        wei: String,
    },
    Solana {
        signature: String,
        slot: String,
        status: String,
    },
    Core {
        time: String,
        hash: String,
        sender: String,
        destination: String,
        amount: String,
    },
    Unsettled {
        txid: String,
        state: String,
        rival: Option<String>,
        in_pool: bool,
    },
}

#[derive(Deserialize)]
struct Outputs {
    #[serde(flatten)]
    record: Record,
    outputs: Vec<Entry>,
    #[serde(default)]
    unsettled: Vec<Entry>,
}

#[derive(Deserialize)]
struct BitcoinBalance {
    #[serde(flatten)]
    record: Record,
    spendable: String,
}

#[derive(Deserialize)]
pub struct Snapshot {
    #[serde(flatten)]
    pub record: Record,
    #[serde(alias = "available")]
    pub balance: String,
    pub escrow: Option<String>,
    pub genesis: Option<String>,
    pub history: Vec<Entry>,
}

pub struct Account {
    pub snapshot: Option<Snapshot>,
    pub tokens: Vec<Token>,
}

pub enum Scan {
    Token {
        account: Arc<Account>,
        index: usize,
    },
    Bitcoin {
        cookie: PathBuf,
        wallet: String,
        birthday: String,
        gap: String,
    },
    Evm {
        block: String,
        count: String,
    },
    Solana {
        limit: String,
    },
    Core {
        start: String,
    },
}

pub fn trusted_block(value: &str) -> bool {
    value
        .strip_prefix("0x")
        .is_some_and(|s| s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()))
}

impl Backend {
    pub fn coins(&self, db: &Path, p: &Profile) -> Result<Vec<Coin>, Error> {
        let rows: Outputs = self.query(db, Query::Utxos, Some(&p.name))?;
        let invalid = || Error::Contract("Invalid Bitcoin outputs. Reload the wallet.".into());
        if rows.record.name != p.name
            || rows.record.chain != "btc"
            || rows.record.network != p.network
            || rows.record.asset != p.asset
        {
            return Err(invalid());
        }
        rows.outputs
            .into_iter()
            .map(|row| {
                let Entry::Bitcoin {
                    txid,
                    vout,
                    sats,
                    state,
                    spender: None,
                    ..
                } = row
                else {
                    return Err(invalid());
                };
                let point = format!("{txid}:{vout}");
                if !payment::outpoint(&point) || sats.parse::<u64>().is_err() {
                    return Err(invalid());
                }
                Ok(Coin { point, sats, state })
            })
            .collect()
    }

    pub fn account(&self, db: &Path, p: &Profile, family: Family) -> Result<Arc<Account>, Error> {
        let name = Some(p.name.as_str());
        let matches = |r: &Record| r.name == p.name && r.chain == p.chain && r.network == p.network;
        let changed = || Error::Contract("The account changed. Reload the wallet.".into());
        let reply = match family {
            Family::Bitcoin => self
                .query::<BitcoinBalance>(db, Query::Balance, name)
                .and_then(|balance| {
                    let mut outputs: Outputs = self.query(db, Query::History, name)?;
                    if outputs.record != balance.record {
                        return Err(changed());
                    }
                    outputs.outputs.extend(outputs.unsettled);
                    Ok(Snapshot {
                        record: balance.record,
                        balance: balance.spendable,
                        escrow: None,
                        genesis: None,
                        history: outputs.outputs,
                    })
                }),
            Family::Evm => self.query(db, Query::Evm, name),
            Family::Solana => self.query(db, Query::Sol, name),
            Family::Core => self.query(db, Query::Hyper, name),
        };
        let snapshot = match reply {
            Err(Error::Refused { code, .. }) if code == "no_snapshot" => None,
            Err(e) => return Err(e),
            Ok(s) => {
                if !matches(&s.record) || (family != Family::Core && s.record.asset != p.asset) {
                    return Err(changed());
                }
                if family == Family::Core && s.escrow.is_none() {
                    return Err(Error::Contract("No escrow balance was returned.".into()));
                }
                Some(s)
            }
        };
        let tokens = if matches!(family, Family::Evm | Family::Solana) {
            let list: Tokens = self.query(db, Query::Tokens, name)?;
            if !list.tokens.iter().all(|t| matches(&t.record)) {
                return Err(changed());
            }
            list.tokens
        } else {
            Vec::new()
        };
        Ok(Arc::new(Account { snapshot, tokens }))
    }

    pub fn sync(
        &self,
        db: &Path,
        p: &Profile,
        port: &str,
        scan: Scan,
        cancel: &AtomicBool,
    ) -> Result<(), Error> {
        let mut command = Command::new(&self.wallet);
        command.arg("--db").arg(database(db)?);
        let mut pin = None;
        match scan {
            Scan::Token { account, index } => {
                let t = &account.tokens[index];
                if p.chain == "sol" {
                    let source = t.account.as_deref().ok_or_else(|| {
                        Error::Contract("The saved token account is missing.".into())
                    })?;
                    command.args(["sol-token", &p.name, port, &t.id, &t.contract, source]);
                } else {
                    command.args([
                        "evm-token",
                        &p.name,
                        port,
                        &t.id,
                        &t.contract,
                        t.decimals.as_deref().unwrap_or("-"),
                    ]);
                }
            }
            Scan::Bitcoin {
                cookie,
                wallet,
                birthday,
                gap,
            } => {
                command
                    .args([
                        "sync",
                        &p.name,
                        "--network",
                        &p.network,
                        "--port",
                        port,
                        "--cookie",
                    ])
                    .arg(cookie)
                    .args([wallet, birthday, gap]);
            }
            Scan::Evm { block, count } => {
                command.args(["evm-sync", &p.name, port]);
                pin = Some(command.get_args().len());
                command.args([block, count]);
            }
            Scan::Solana { limit } => {
                command.args(["sol-sync", &p.name, port, &limit]);
            }
            Scan::Core { start } => {
                command.args(["hyper-sync", &p.name, port, &start]);
            }
        }
        let output = run(command, Wait::Sync { cancel, pin })?;
        if !output.status.success() || output.stdout.is_empty() {
            return Err(write_error(&output.stderr));
        }
        Ok(())
    }
}

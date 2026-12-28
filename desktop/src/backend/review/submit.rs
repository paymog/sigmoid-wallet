use super::*;

pub const UNKNOWN: &str = "The wallet does not know whether this payment was sent. Check its status. Do not send it again.";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Related {
    pub name: String,
    pub kind: String,
    pub outcome: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AllowanceResult {
    #[serde(skip)]
    pub token: Option<TokenId>,
    pub asset: String,
    pub spender: String,
    pub prior: String,
    pub target: String,
    pub status: Option<String>,
    pub observed: Option<String>,
    pub block: Option<String>,
}

impl AllowanceResult {
    fn valid(&self, outcome: &str) -> bool {
        if !identifier(&self.asset)
            || !valid_spender(&self.spender)
            || !units256(&self.prior)
            || !units256(&self.target)
            || self.target == UNLIMITED
            || (self.prior == "0") == (self.target == "0")
        {
            return false;
        }
        match (
            self.status.as_deref(),
            self.observed.as_deref(),
            self.block.as_deref(),
        ) {
            (None, None, None) => !matches!(outcome, "confirmed" | "failed"),
            (Some("unknown"), None, None) => matches!(outcome, "confirmed" | "failed"),
            (Some(status), Some(amount), Some(block))
                if units256(amount) && trusted_block(block) =>
            {
                match status {
                    "set" => outcome == "confirmed" && amount == self.target,
                    "different" => outcome == "confirmed" && amount != self.target,
                    "failed" => outcome == "failed",
                    _ => false,
                }
            }
            _ => false,
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Outcome {
    pub allowance: Option<AllowanceResult>,
    pub name: String,
    pub identity: String,
    profile: String,
    chain: String,
    network: String,
    pub outcome: String,
    pub detail: String,
    pub checked_at: Option<String>,
    pub txid: String,
    pub actions: Vec<String>,
    pub related: Vec<Related>,
}
impl Outcome {
    pub(super) fn matches(&self, p: &Profile) -> bool {
        self.profile == p.name
            && self.allowance.as_ref().is_none_or(|a| {
                matches!(p.chain.as_str(), "eth" | "hype" | "base") && a.valid(&self.outcome)
            })
            && self.chain == p.chain
            && self.network == p.network
            && self.identity.len() == 64
            && self.identity.bytes().all(|b| b.is_ascii_hexdigit())
            && matches!(
                self.outcome.as_str(),
                "unsent"
                    | "uncertain"
                    | "submitted"
                    | "confirmed"
                    | "finalized"
                    | "failed"
                    | "replaced"
                    | "expired"
            )
    }

    pub fn allows(&self, action: &str) -> bool {
        self.actions.iter().any(|a| a == action)
    }
    pub fn family(&self, p: &Profile) -> Family {
        if p.chain == "hype" && (self.allowance.is_some() || !self.txid.is_empty()) {
            Family::Evm
        } else {
            p.family()
        }
    }
}

pub struct Node {
    pub port: String,
    pub cookie: Option<PathBuf>,
}

pub struct ChangeRequest {
    pub action: String,
    pub plan: String,
    pub node: Node,
    pub priority: String,
    pub rate: String,
    pub cap: String,
}

impl Backend {
    pub fn outcome(&self, db: &Path, p: &Profile, name: &str) -> Result<Outcome, Error> {
        let mut r: Outcome = self.query(db, Query::Outcome, Some(name))?;
        let invalid = || Error::Contract("Invalid payment status.".into());
        if r.name != name || !r.matches(p) {
            return Err(invalid());
        }
        if let Some(a) = &mut r.allowance {
            let account = self.account(db, p, Family::Evm)?;
            let mut matches = account.tokens.iter().filter(|t| t.id == a.asset);
            let token = matches.next().ok_or_else(invalid)?;
            if matches.next().is_some() {
                return Err(invalid());
            }
            a.token = Some(token.saved_id());
        }
        Ok(r)
    }

    pub fn refresh(
        &self,
        db: &Path,
        p: &Profile,
        saved: &Outcome,
        port: &str,
        scan: Option<Scan>,
    ) -> Result<(), Error> {
        if self.outcome(db, p, &saved.name)?.identity != saved.identity {
            return Err(Error::Write(
                "The plan changed. Open Payments again.".into(),
            ));
        }
        let command = match saved.family(p) {
            Family::Bitcoin => {
                return self.sync(
                    db,
                    p,
                    port,
                    scan.ok_or_else(|| Error::Write("Check the Bitcoin scan settings.".into()))?,
                    &AtomicBool::new(false),
                );
            }
            Family::Solana => "sol-status",
            Family::Evm => "evm-status",
            Family::Core => "hyper-status",
        };
        let mut cmd = Command::new(&self.wallet);
        cmd.arg("--db")
            .arg(database(db)?)
            .args([command, &saved.name, port]);
        let result = run(cmd, Wait::Deadline(Duration::from_secs(60)))?;
        if !result.status.success() {
            return Err(write_error(&result.stderr));
        }
        Ok(())
    }

    pub fn change_payment(
        &self,
        db: &Path,
        p: &Profile,
        parent: &Outcome,
        request: ChangeRequest,
    ) -> Result<String, Error> {
        let ChangeRequest {
            action,
            plan,
            node,
            priority,
            rate,
            cap,
        } = request;
        let current = self.outcome(db, p, &parent.name)?;
        if current.identity != parent.identity || !current.allows(&action) {
            return Err(Error::Write(
                "This payment changed. Check its status.".into(),
            ));
        }
        if !identifier(&plan) {
            return Err(Error::Write(
                "Choose a new plan name with 1–64 letters, digits, hyphens or underscores.".into(),
            ));
        }
        self.unused(db, &plan)?;
        let mut cmd = Command::new(&self.wallet);
        cmd.arg("--db").arg(database(db)?);
        match action.as_str() {
            "speed_up" | "cancel" => {
                cmd.args([
                    if action == "cancel" {
                        "evm-cancel"
                    } else {
                        "evm-speed-up"
                    },
                    &parent.name,
                    &node.port,
                    &plan,
                ])
                .arg(self.units("Priority", "evm", "9", &priority)?)
                .arg(self.units("Maximum price", "evm", "9", &rate)?)
                .arg(self.units(p.fee_limit(), "evm", "18", &cap)?);
            }
            "bump" | "child_fee" => {
                let child = action == "child_fee";
                cmd.args([
                    if child { "cpfp" } else { "bump" },
                    &parent.name,
                    "--network",
                    &p.network,
                    "--port",
                    &node.port,
                    "--cookie",
                ])
                .arg(
                    node.cookie
                        .ok_or_else(|| Error::Write("Choose a cookie file.".into()))?,
                )
                .arg(&plan);
                if child {
                    cmd.arg(priority);
                }
                cmd.args([rate, cap]);
            }
            _ => return Err(Error::Write("Unknown fee change.".into())),
        }
        let result = run(cmd, Wait::Deadline(Duration::from_secs(60)))?;
        if !result.status.success() {
            return Err(write_error(&result.stderr));
        }
        Ok(plan)
    }
}

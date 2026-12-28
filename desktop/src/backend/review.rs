use super::*;
mod exchange;
pub use exchange::*;
mod submit;
pub use submit::*;

#[derive(Deserialize)]
struct Payments {
    rows: Vec<PaymentRow>,
}

#[derive(Deserialize)]
#[serde(untagged)]
pub enum PaymentRow {
    Unreadable { name: String, error: String },
    Saved(Box<Outcome>),
}

#[derive(Clone, Deserialize, PartialEq)]
pub struct Plan {
    pub identity: String,
    pub name: String,
    profile: String,
    chain: String,
    network: String,
    state: String,
}

#[derive(Deserialize)]
pub struct Asset {
    pub kind: String,
    pub id: Option<String>,
    pub name: Option<String>,
    pub decimals: Option<u8>,
}

#[derive(Deserialize)]
pub struct Destination {
    pub to: String,
    pub role: String,
    pub asset: Asset,
    pub amount: String,
}

#[derive(Deserialize)]
pub struct Fee {
    pub kind: String,
    pub amount: String,
    pub cap: Option<String>,
}

#[derive(Deserialize)]
pub struct Check {
    pub name: String,
    pub result: String,
    pub basis: String,
}

#[derive(Deserialize)]
pub struct Facts {
    #[serde(flatten)]
    pub plan: Plan,
    pub outputs: Vec<Destination>,
    allowance: Option<serde::de::IgnoredAny>,
    pub checks: Vec<Check>,
    pub fee: Fee,
}

#[derive(Deserialize, PartialEq)]
pub struct Change {
    pub account: String,
    pub role: String,
    pub asset: BalanceAsset,
    pub before: String,
    pub after: String,
    pub delta: String,
}

#[derive(Deserialize, PartialEq)]
pub struct BalanceAsset {
    pub kind: String,
    pub id: Option<String>,
    pub decimals: Option<u8>,
}

#[derive(Deserialize, PartialEq)]
pub struct Missing {
    pub account: String,
    pub asset: BalanceAsset,
    pub reason: String,
}

#[derive(Deserialize, PartialEq)]
pub struct Point {
    pub kind: String,
    pub height: String,
    pub id: String,
}

#[derive(Deserialize, PartialEq)]
struct EstimatedFee {
    max: String,
}

#[derive(Deserialize, PartialEq)]
pub struct Report {
    version: u32,
    plan: String,
    pub status: String,
    pub reason: Option<String>,
    pub point: Option<Point>,
    pub changes: Vec<Change>,
    pub missing: Vec<Missing>,
    fee: EstimatedFee,
}

#[derive(Deserialize)]
pub struct Preview {
    identity: String,
    pub binding: String,
    pub observation: String,
    pub at: Option<String>,
    pub report: Option<Report>,
}

pub struct Review {
    pub facts: Facts,
    pub preview: Preview,
    pub simulation_error: Option<String>,
    pub family: Family,
}

impl Review {
    pub fn identity(&self) -> &str {
        &self.facts.plan.identity
    }

    pub fn may_export(&self, current_identity: &str) -> bool {
        self.allowed(current_identity, false)
    }

    pub fn allowed(&self, current_identity: &str, retry: bool) -> bool {
        self.identity() == current_identity
            && self.preview.identity == current_identity
            && self.preview.binding != "mismatch"
            && if retry {
                matches!(self.facts.plan.state.as_str(), "missing" | "attempting")
            } else {
                self.facts.plan.state == "prepared"
            }
            && !self.facts.checks.is_empty()
            && self
                .facts
                .checks
                .iter()
                .all(|c| matches!(c.result.as_str(), "pass" | "unknown"))
            && self
                .preview
                .report
                .as_ref()
                .is_none_or(|r| r.status != "failed")
    }
}

fn identifier(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= 64
        && !secret(name)
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
}

impl Backend {
    pub fn payments(&self, db: &Path, profile: &Profile) -> Result<Vec<PaymentRow>, Error> {
        let mut payments: Payments = self.query(db, Query::Payments, Some(&profile.name))?;
        for row in &mut payments.rows {
            if let PaymentRow::Saved(item) = row
                && (!identifier(&item.name) || !item.matches(profile))
            {
                *row = PaymentRow::Unreadable {
                    name: std::mem::take(&mut item.name),
                    error: "Cannot read this payment.".into(),
                };
            }
        }
        Ok(payments.rows)
    }

    pub fn review(
        &self,
        db: &Path,
        profile: &Profile,
        name: &str,
        expected: Option<&str>,
        port: Option<&str>,
    ) -> Result<Review, Error> {
        let changed = || {
            Error::Contract(
                "The plan changed. Return to Payments and review it again. Export blocked.".into(),
            )
        };
        let facts: Facts = self.query(db, Query::Review, Some(name))?;
        if facts.allowance.is_some() {
            return Err(Error::Contract(
                "Use the command line to review and sign allowance changes.".into(),
            ));
        }
        let plan = &facts.plan;
        if plan.profile != profile.name
            || plan.chain != profile.chain
            || plan.network != profile.network
            || plan.name != name
            || plan.identity.len() != 64
            || !plan.identity.bytes().all(|x| x.is_ascii_hexdigit())
            || expected.is_some_and(|x| x != plan.identity)
            || facts.outputs.is_empty()
            || facts
                .outputs
                .iter()
                .any(|o| o.asset.name.as_deref().is_some_and(|n| !identifier(n)))
        {
            return Err(changed());
        }
        let family = if plan.chain == "hype"
            && !facts.outputs[0]
                .asset
                .id
                .as_deref()
                .is_some_and(|s| s.starts_with("HYPE:"))
        {
            Family::Evm
        } else {
            profile.family()
        };
        let mut simulation_error = None;
        let simulation = if let Some(port) = port {
            let command = match family {
                Family::Evm => "evm-preview",
                Family::Solana => "sol-preview",
                _ => return Err(changed()),
            };
            let mut cmd = Command::new(&self.wallet);
            cmd.arg("--db")
                .arg(database(db)?)
                .args([command, name, port]);
            match run(cmd, Wait::Deadline(Duration::from_secs(60))) {
                Ok(output) if output.status.success() => {
                    Some(serde_json::from_slice::<Report>(&output.stdout).map_err(|_| changed())?)
                }
                Ok(output) => {
                    let message = first_message(&output.stderr);
                    simulation_error = Some(match message.as_str() {
                        "Missing or invalid RPC response" => {
                            "No valid reply from the local node. Check the port and the node."
                                .into()
                        }
                        "Wrong EVM chain ID" => "The node is on the wrong network.".into(),
                        "" => "The wallet stopped without a reply.".into(),
                        _ => message,
                    });
                    None
                }
                Err(Error::Reader(error) | Error::Write(error)) => {
                    simulation_error = Some(error);
                    None
                }
                Err(error) => return Err(error),
            }
        } else {
            None
        };
        let preview: Preview = self.query(db, Query::Preview, Some(name))?;
        let current: Plan = self.query(db, Query::Plan, Some(name))?;
        if current != *plan || preview.identity != current.identity {
            return Err(changed());
        }
        match (&*preview.binding, &preview.report) {
            ("none" | "mismatch", None) if simulation.is_none() => (),
            ("current", Some(r))
                if r.version == 1
                    && r.plan == name
                    && r.fee.max == facts.fee.amount
                    && matches!(
                        r.status.as_str(),
                        "complete" | "partial" | "failed" | "unavailable"
                    )
                    && simulation.as_ref().is_none_or(|s| s == r) => {}
            _ => return Err(changed()),
        }
        Ok(Review {
            facts,
            preview,
            simulation_error,
            family,
        })
    }
}

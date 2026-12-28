use super::*;
mod exchange;
pub use exchange::*;
mod submit;
pub use submit::*;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Payments {
    #[serde(rename = "plans")]
    _plans: serde::de::IgnoredAny,
    rows: Vec<PaymentRow>,
}

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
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
#[serde(deny_unknown_fields)]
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
#[serde(deny_unknown_fields)]
pub struct Fee {
    pub kind: String,
    pub amount: String,
    pub cap: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Check {
    pub name: String,
    pub result: String,
    pub basis: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ApprovalReview {
    pub asset: Asset,
    pub spender: String,
    pub target: String,
    #[serde(skip)]
    pub prior: String,
    pub nonce: String,
    pub gas: String,
    pub priority: String,
    pub price: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Facts {
    #[serde(flatten)]
    pub plan: Plan,
    pub outputs: Vec<Destination>,
    pub allowance: Option<ApprovalReview>,
    pub checks: Vec<Check>,
    pub fee: Fee,
    #[serde(rename = "baseFeeEstimate")]
    pub base_fee: Option<BaseFee>,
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
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct BaseFee {
    block: String,
    execution_max_wei: String,
    pub data_estimate_wei: String,
    pub operator_estimate_wei: String,
    pub total_estimate_wei: String,
    balance_margin_wei: String,
}

impl BaseFee {
    fn valid(&self, fee: &Fee) -> bool {
        trusted_block(&self.block)
            && fee.kind == "execution_maximum"
            && fee.amount == self.execution_max_wei
            && fee.cap.as_deref().is_some_and(units256)
            && [
                &self.execution_max_wei,
                &self.data_estimate_wei,
                &self.operator_estimate_wei,
                &self.total_estimate_wei,
                &self.balance_margin_wei,
            ]
            .into_iter()
            .all(|n| units256(n))
    }
}

#[derive(Deserialize, PartialEq)]
#[serde(untagged, deny_unknown_fields)]
enum EstimatedFee {
    Execution { max: String },
    Base(BaseFee),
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
    pub preview: Option<Preview>,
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
            && match &self.preview {
                None => self.facts.allowance.is_some(),
                Some(preview) => {
                    preview.identity == current_identity
                        && preview.binding != "mismatch"
                        && preview.report.as_ref().is_none_or(|r| r.status != "failed")
                }
            }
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
        let mut facts: Facts = self.query(db, Query::Review, Some(name))?;
        let plan = &facts.plan;
        if plan.profile != profile.name
            || plan.chain != profile.chain
            || plan.network != profile.network
            || plan.name != name
            || match &facts.base_fee {
                Some(estimate) => plan.chain != "base" || !estimate.valid(&facts.fee),
                None => plan.chain == "base",
            }
            || plan.identity.len() != 64
            || !plan.identity.bytes().all(|x| x.is_ascii_hexdigit())
            || expected.is_some_and(|x| x != plan.identity)
            || facts.outputs.is_empty() != facts.allowance.is_some()
            || facts
                .outputs
                .iter()
                .any(|o| o.asset.name.as_deref().is_some_and(|n| !identifier(n)))
        {
            return Err(changed());
        }
        let family = if let Some(a) = &mut facts.allowance {
            let outcome = self.outcome(db, profile, name)?;
            let saved = outcome.allowance.ok_or_else(changed)?;
            let token = saved.token.ok_or_else(changed)?;
            if outcome.identity != plan.identity
                || saved.spender != a.spender
                || saved.target != a.target
                || a.asset.kind != "token"
                || a.asset.id.as_ref() != Some(&token.contract)
                || a.asset.name.as_ref().is_some_and(|n| n != &token.id)
                || a.asset
                    .decimals
                    .is_some_and(|d| token.scale != d.to_string())
                || ![&a.nonce, &a.gas, &a.priority, &a.price, &facts.fee.amount]
                    .into_iter()
                    .all(|n| units256(n))
                || (facts.base_fee.is_none() && facts.fee.kind != "maximum")
                || !facts.fee.cap.as_deref().is_some_and(units256)
                || port.is_some()
            {
                return Err(changed());
            }
            a.prior = saved.prior;
            a.asset.decimals = token.scale.parse().ok();
            self.current(db, plan).map_err(|_| changed())?;
            return Ok(Review {
                facts,
                preview: None,
                simulation_error: None,
                family: Family::Evm,
            });
        } else if plan.chain == "hype"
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
                    && match (&r.fee, &facts.base_fee) {
                        (EstimatedFee::Execution { max }, None) => max == &facts.fee.amount,
                        (EstimatedFee::Base(fee), Some(saved)) => fee == saved,
                        _ => false,
                    }
                    && matches!(
                        r.status.as_str(),
                        "complete" | "partial" | "failed" | "unavailable"
                    )
                    && simulation.as_ref().is_none_or(|s| s == r) => {}
            _ => return Err(changed()),
        }
        Ok(Review {
            facts,
            preview: Some(preview),
            simulation_error,
            family,
        })
    }
}

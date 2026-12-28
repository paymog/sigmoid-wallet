use super::*;
use crate::backend::{BalanceAsset, Review};
use balances::{amount, label, native};
use std::time::{SystemTime, UNIX_EPOCH};
mod allowances;
mod exchange;
use exchange::Exchange;
mod submit;
use crate::backend::{Outcome, PaymentRow};
use submit::Status;

pub(super) enum View {
    Loading,
    Allowances(allowances::Allowances),
    Plans(Vec<PaymentRow>),
    Status(Box<Status>),
    Payment(String, Box<Review>, Box<Exchange>),
    Refused(Error),
}

impl Shell {
    pub(super) fn review(
        &mut self,
        plan: Option<String>,
        port: Option<String>,
        cx: &mut Context<Self>,
    ) {
        let (State::Ready(profiles), Ok(backend), Some(file)) =
            (&self.state, &self.backend, &self.file)
        else {
            return;
        };
        if self.saving {
            return;
        }
        let expected = match &self.reviewing {
            Some(View::Payment(_, r, _)) => Some(r.identity().to_owned()),
            _ => None,
        };
        let (profile, backend, file) =
            (profiles[self.chosen].clone(), backend.clone(), file.clone());
        self.paying = None;
        self.error = None;
        self.reviewing = Some(View::Loading);
        let reply = cx.background_spawn(async move {
            match plan {
                Some(name) => backend
                    .review(&file, &profile, &name, expected.as_deref(), port.as_deref())
                    .map(|review| View::Payment(name, Box::new(review), Box::default())),
                None => backend.payments(&file, &profile).map(View::Plans),
            }
        });
        self.snapshot_load = Some(cx.spawn(async move |this, cx| {
            let result = reply.await;
            let _ = this.update(cx, |this, cx| {
                this.reviewing = Some(result.unwrap_or_else(View::Refused));
                cx.notify();
            });
        }));
        cx.notify();
    }

    fn simulate(&mut self, _: &ClickEvent, _: &mut Window, cx: &mut Context<Self>) {
        let (Some(View::Payment(name, r, _)), State::Ready(rows)) =
            (&mut self.reviewing, &self.state)
        else {
            return;
        };
        let key = (rows[self.chosen].name.clone(), r.family);
        match self.settings[&key].port(cx) {
            Ok(port) => {
                let name = name.clone();
                self.review(Some(name), Some(port), cx);
            }
            Err(e) => {
                r.simulation_error = Some(e.into());
                cx.notify();
            }
        }
    }
}

fn basis(code: &str) -> &'static str {
    match code {
        "signed" => "Fixed by what you sign",
        "wallet" => "Checked against this wallet",
        _ => "Reported by the node",
    }
}

fn owner(sender: bool, account: &str, asset: &BalanceAsset, native: &str) -> String {
    let role = if sender { "Sender" } else { "Recipient" };
    match &asset.id {
        Some(id) => format!("{role}  {account}\nAsset  {id}"),
        None => format!("{role}  {account} · {native}"),
    }
}

fn age(at: Option<&str>) -> String {
    let seconds = at.and_then(|s| s.parse().ok()).and_then(|t| {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .ok()?
            .as_secs()
            .checked_sub(t)
    });
    match seconds {
        Some(s) if s < 60 => format!("{s} seconds ago"),
        Some(s) if s < 3600 => format!("{} min ago", s / 60),
        Some(s) => format!("{} h ago", s / 3600),
        None => "Age unknown".into(),
    }
}

fn simulation(
    r: &Review,
    profile: &Profile,
    settings: Option<&Settings>,
    cx: &mut Context<Shell>,
) -> impl IntoElement + use<> {
    let preview = r.preview.as_ref().unwrap();
    let mut section = div()
        .flex()
        .flex_col()
        .gap_2()
        .flex_shrink_0()
        .pt_2()
        .border_t_1()
        .border_color(cx.theme().border)
        .child(div().font_semibold().child("Simulated changes"))
        .child(label(
            "estimate",
            "Reported by the node. This is an estimate, not a guarantee. Fees are separate.".into(),
        ));
    if let Some(s) = settings.filter(|_| matches!(r.family, Family::Evm | Family::Solana)) {
        section = section.child(
            div()
                .flex()
                .items_end()
                .gap_3()
                .child(s.port_field())
                .child(
                    Button::new("simulate")
                        .primary()
                        .label("Simulate")
                        .on_click(cx.listener(Shell::simulate)),
                ),
        );
    }
    if let Some(error) = &r.simulation_error {
        section = section.child(
            label(
                "simulation-error",
                format!("The simulation did not run. {error}"),
            )
            .font_medium(),
        );
    }
    let Some(report) = &preview.report else {
        let warning = if preview.binding == "mismatch" {
            "Stale or invalid simulation. It does not match this plan. Export blocked."
        } else {
            "No simulation is available. Check the payment independently."
        };
        return section.child(label("simulation", warning.into()).font_medium());
    };
    let freshness = match preview.observation.as_str() {
        "changed" => "Stale. The wallet has synced a different block.",
        "same" => "The block matches the last sync.",
        "stale" => "Stale balance. The simulation used a later slot. Refresh the balance.",
        "fresh" => "The balance is at least as recent as the simulation.",
        _ if r.family == Family::Solana => "Balance age unknown. Refresh the balance.",
        _ => "The wallet cannot verify freshness.",
    };
    let status = match report.status.as_str() {
        "failed" => "Failed. Export blocked.",
        "unavailable" => "Unavailable.",
        "partial" => "Partial estimate.",
        _ => "Complete estimate.",
    };
    section = section.child(
        label(
            "simulation",
            format!(
                "{status} {}\n{} · {freshness}",
                report.reason.as_deref().unwrap_or(""),
                age(preview.at.as_deref())
            ),
        )
        .font_medium(),
    );
    if let Some(p) = &report.point {
        section = section.child(label(
            "point",
            format!("{} {} · {}", p.kind, p.height, p.id),
        ));
    }
    let (scale, unit, base) = balances::denomination(r.family, profile.chain == "hype");
    for (i, c) in report.changes.iter().enumerate() {
        let display = |raw: &str, sign: &str| match (&c.asset.id, c.asset.decimals) {
            (None, _) => balances::signed_amount(raw, sign, scale, unit, base),
            (Some(id), Some(decimals)) => {
                let name = r
                    .facts
                    .outputs
                    .iter()
                    .find(|o| o.asset.id.as_ref() == Some(id))
                    .and_then(|o| o.asset.name.as_deref())
                    .unwrap_or("tokens");
                balances::signed_amount(raw, sign, decimals.into(), name, "base units")
            }
            (Some(_), None) => format!("{sign}{raw} base units · decimals unknown"),
        };
        let (delta, sign) = match c.delta.strip_prefix('-') {
            Some(digits) => (digits, "-"),
            None => (c.delta.as_str(), if c.delta == "0" { "" } else { "+" }),
        };
        section = section.child(label(
            ("delta", i),
            format!(
                "{}\nChange  {}\nBefore  {}\nAfter  {}",
                owner(c.role == "sender", &c.account, &c.asset, unit),
                display(delta, sign),
                display(&c.before, ""),
                display(&c.after, "")
            ),
        ));
    }
    for (i, m) in report.missing.iter().enumerate() {
        let sender = if r.family == Family::Evm {
            m.account.eq_ignore_ascii_case(&profile.address)
        } else {
            m.account == profile.address
        };
        section = section.child(label(
            ("missing", i),
            format!(
                "{}\nMissing balance. {}",
                owner(sender, &m.account, &m.asset, unit),
                m.reason
            ),
        ));
    }
    section
}

impl View {
    pub(super) fn render(
        &self,
        p: &Profile,
        settings: &HashMap<(String, Family), Settings>,
        scroll: &ScrollHandle,
        cx: &mut Context<Shell>,
    ) -> gpui_kit::AnyElement {
        let mut body = div()
            .id("review-body")
            .flex_1()
            .min_h_0()
            .overflow_y_scroll()
            .flex()
            .flex_col()
            .gap_3();
        let mut title = format!("Payments · {}", p.name);
        match self {
            Self::Loading => body = body.child(Spinner::new()),
            Self::Allowances(view) => {
                title = format!("Allowances · {} · {}", p.name, network_name(p, Family::Evm));
                body = body.child(view.render(&settings[&(p.name.clone(), Family::Evm)], cx));
            }
            Self::Refused(e) => {
                body = body.child(
                    div()
                        .id("refused")
                        .role(Role::Alert)
                        .aria_label(e.to_string())
                        .test_support()
                        .child(
                            Alert::error("review-error", e.to_string()).title("Check the payment"),
                        ),
                )
            }
            Self::Status(s) => {
                title = format!(
                    "{} · {} · {}",
                    s.saved.name,
                    p.name,
                    network_name(p, s.saved.family(p))
                );
                body = body.child(s.render(&settings[&(p.name.clone(), s.saved.family(p))], p, cx));
            }
            Self::Plans(rows) => {
                if rows.is_empty() {
                    body = body.child(label("no-plans", "No payments for this account.".into()));
                }
                for (i, row) in rows.iter().enumerate() {
                    let item = match row {
                        PaymentRow::Saved(item) => item,
                        PaymentRow::Unreadable { name, error } => {
                            body = body.child(label(("payment", i), format!("{name} · {error}")));
                            continue;
                        }
                    };
                    let name = item.name.clone();
                    let review = name.clone();
                    body =
                        body.child(
                            div()
                                .flex()
                                .items_center()
                                .gap_2()
                                .flex_shrink_0()
                                .child(div().flex_1().child(label(
                                    ("payment", i),
                                    format!("{name} · {}", item.outcome),
                                )))
                                .when(item.outcome == "unsent", |d| {
                                    d.child(
                                        Button::new(("review", i))
                                            .label(format!("Review {review}"))
                                            .on_click(cx.listener(move |this, _, window, cx| {
                                                this.payment_settings(window, cx);
                                                this.review(Some(review.clone()), None, cx);
                                            })),
                                    )
                                })
                                .child(Button::new(("status", i)).label("Status").on_click(
                                    cx.listener(move |this, _, window, cx| {
                                        this.payment_settings(window, cx);
                                        this.open_status(name.clone(), cx);
                                    }),
                                )),
                        );
                }
            }
            Self::Payment(name, r, exchange) => {
                if exchange.confirming {
                    body = body.track_scroll(scroll);
                }
                title = format!("Review · {} · {}", p.name, network_name(p, r.family));
                let allowed = r.allowed(r.identity(), exchange.retry);
                if exchange.confirming {
                    title = format!("Confirm · {} · {}", p.name, network_name(p, r.family));
                }
                let status = if exchange.confirming {
                    "Check every detail before you confirm."
                } else if exchange.retry {
                    if exchange.signatures.signed.is_some() {
                        "The original signed payment is ready to retry."
                    } else {
                        "Import the same signed file to retry."
                    }
                } else if exchange.signatures.signed.is_some() {
                    "Signatures match this plan. Nothing was sent."
                } else if exchange.signatures.progress.is_some() {
                    "More signatures are needed. Nothing was sent."
                } else if allowed {
                    "Nothing was signed or sent."
                } else {
                    "Export blocked."
                };
                body = body.child(
                    label("saved", format!("Saved plan {name}. {status}"))
                        .font_semibold()
                        .text_lg()
                        .when(!allowed, |s| s.text_color(cx.theme().danger)),
                );
                if allowed && !exchange.confirming {
                    body = body.child(exchange.render(cx));
                }
                let hype = p.chain == "hype";
                if let Some(a) = &r.facts.allowance {
                    let action = if a.target == "0" {
                        "Revoke allowance"
                    } else {
                        "Grant allowance"
                    };
                    let contract = a.asset.id.as_deref().unwrap();
                    let prior = allowances::quantity(&a.prior, a.asset.decimals);
                    let target = allowances::quantity(&a.target, a.asset.decimals);
                    let details = format!(
                        "{action}\nContract {contract}\nSpender {}\nAt preparation  {prior}\nNew allowance  {target}\nNonce {} · Gas limit {}\nPriority {} wei per gas · Maximum {} wei per gas",
                        a.spender, a.nonce, a.gas, a.priority, a.price
                    );
                    let warning = if a.target == "0" {
                        "The spender can use the old allowance until the change confirms."
                    } else {
                        "This lets the spender use your tokens up to the new allowance."
                    };
                    body = body
                        .child(label("approval", details).font_medium())
                        .child(label(
                            "approval-warning",
                            format!("{warning} Check the request on the offline signer."),
                        ));
                }
                for (i, row) in r.facts.outputs.iter().enumerate() {
                    let role = if row.role == "change" {
                        "Change"
                    } else {
                        "Recipient"
                    };
                    let a = &row.asset;
                    let units = if a.kind == "native" {
                        native(&row.amount, r.family, hype)
                    } else if let Some(scale) = a.decimals {
                        amount(
                            &row.amount,
                            scale.into(),
                            a.name.as_deref().unwrap_or("tokens"),
                            "base units",
                        )
                    } else {
                        format!(
                            "{} base units · {} · decimals unknown",
                            row.amount,
                            a.name.as_deref().unwrap_or("Unnamed token")
                        )
                    };
                    let mut text = format!("{role}  {}\n{units}", row.to);
                    if let Some(id) = &a.id {
                        text.push_str(&format!("\nAsset  {id}"));
                    }
                    body = body.child(label(("output", i), text).font_medium());
                }
                let fee = &r.facts.fee;
                let kind = if r.facts.base_fee.is_some() {
                    "Maximum execution fee"
                } else if fee.kind == "exact" {
                    "Exact fee"
                } else {
                    "Maximum fee"
                };
                let mut cost = format!("{kind}  {}", native(&fee.amount, r.family, hype));
                if let Some(estimate) = &r.facts.base_fee {
                    cost.push_str(&format!(
                        "\nExecution budget  {}\nL1 data estimate  {} wei\nOperator estimate  {} wei\nEstimated total  {} wei\nData and operator fees can rise. Only execution is capped.",
                        native(fee.cap.as_deref().unwrap(), r.family, hype),
                        estimate.data_estimate_wei,
                        estimate.operator_estimate_wei,
                        estimate.total_estimate_wei,
                    ));
                } else if let Some(cap) = &fee.cap {
                    cost.push_str(&format!("\nFee cap  {}", native(cap, r.family, hype)));
                }
                body = body.child(label("fee", cost));
                let mut checks = div()
                    .flex()
                    .flex_col()
                    .flex_shrink_0()
                    .gap_1()
                    .child(div().font_semibold().child("Checks"));
                for (i, c) in r.facts.checks.iter().enumerate() {
                    let result = match c.result.as_str() {
                        "pass" => "Passed",
                        "fail" => "Failed",
                        _ => "Unknown",
                    };
                    checks = checks.child(
                        label(
                            ("check", i),
                            if c.result == "unknown" {
                                format!("{result}: {}", c.name)
                            } else {
                                format!("{result}: {} · {}", c.name, basis(&c.basis))
                            },
                        )
                        .when(c.result == "fail", |s| s.text_color(cx.theme().danger)),
                    );
                }
                body = body
                    .child(checks)
                    .when(r.facts.allowance.is_none(), |body| {
                        body.child(simulation(
                            r,
                            p,
                            settings
                                .get(&(p.name.clone(), r.family))
                                .filter(|_| !exchange.confirming && !exchange.retry),
                            cx,
                        ))
                    })
                    .child(label(
                        "identity",
                        format!("Plan identity\n{}", r.identity()),
                    ));
                if exchange.confirming {
                    let node = &settings[&(p.name.clone(), r.family)];
                    body = body.child(node.port_field());
                    if r.family == Family::Bitcoin {
                        body = body.child(node.cookie_field(cx));
                    }
                    body = body.child(
                        div()
                            .flex()
                            .gap_3()
                            .flex_shrink_0()
                            .child(
                                Button::new("cancel-send")
                                    .label("Go back")
                                    .on_click(cx.listener(Shell::cancel_payment)),
                            )
                            .child(
                                Button::new("confirm-send")
                                    .label(if exchange.retry {
                                        "Confirm retry"
                                    } else if r.facts.allowance.is_some() {
                                        "Confirm allowance change"
                                    } else {
                                        "Confirm payment"
                                    })
                                    .primary()
                                    .on_click(cx.listener(Shell::send_payment)),
                            ),
                    );
                }
            }
        }
        div()
            .size_full()
            .flex()
            .flex_col()
            .gap_3()
            .p_4()
            .child(
                div()
                    .flex()
                    .items_center()
                    .gap_2()
                    .child(
                        div()
                            .flex_1()
                            .min_w_0()
                            .font_semibold()
                            .text_lg()
                            .child(title),
                    )
                    .when_some(
                        match self {
                            Self::Payment(name, _, e) if !e.confirming && !e.retry => {
                                Some(name.clone())
                            }
                            _ => None,
                        },
                        |header, name| {
                            header.child(Button::new("recheck").label("Check again").on_click(
                                cx.listener(move |this, _, _, cx| {
                                    this.review(Some(name.clone()), None, cx)
                                }),
                            ))
                        },
                    )
                    .child(Button::new("back").label("Balances").on_click(cx.listener(
                        |this, _, window, cx| {
                            let State::Ready(rows) = &this.state else {
                                return;
                            };
                            let p = rows[this.chosen].clone();
                            this.error = None;
                            this.focus.focus(window, cx);
                            this.load_account(&p, cx);
                        },
                    ))),
            )
            .child(body)
            .into_any_element()
    }
}

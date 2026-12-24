use super::*;
use crate::backend::{BalanceAsset, Review};
use balances::{amount, label, native};
use std::time::{SystemTime, UNIX_EPOCH};
mod exchange;
use exchange::Exchange;

pub(super) enum View {
    Loading,
    Plans(Vec<String>),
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
                None => backend.plans(&file, &profile).map(View::Plans),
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
    let preview = &r.preview;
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
        let mut title = format!("Saved plans · {}", p.name);
        match self {
            Self::Loading => body = body.child(Spinner::new()),
            Self::Refused(e) => {
                body = body.child(
                    div()
                        .id("refused")
                        .role(Role::Alert)
                        .aria_label(format!("Export blocked. {e}"))
                        .test_support()
                        .child(Alert::error("review-error", e.to_string()).title("Export blocked")),
                )
            }
            Self::Plans(names) => {
                if names.is_empty() {
                    body = body.child(label(
                        "no-plans",
                        "No unsigned plans for this account.".into(),
                    ));
                }
                for (i, name) in names.iter().enumerate() {
                    let name = name.clone();
                    body = body.child(
                        Button::new(("review", i))
                            .label(format!("Review {name}"))
                            .flex_shrink_0()
                            .on_click(cx.listener(move |this, _, window, cx| {
                                let State::Ready(rows) = &this.state else {
                                    return;
                                };
                                let p = &rows[this.chosen];
                                let family = if p.chain == "sol" {
                                    Family::Solana
                                } else {
                                    Family::Evm
                                };
                                if p.chain != "btc" {
                                    this.settings
                                        .entry((p.name.clone(), family))
                                        .or_insert_with(|| {
                                            Settings::new(p, family, "", window, cx)
                                        });
                                }
                                this.review(Some(name.clone()), None, cx);
                            })),
                    );
                }
            }
            Self::Payment(name, r, exchange) => {
                title = format!("Review · {} · {}", p.name, network_name(p, r.family));
                let allowed = r.may_export(r.identity());
                let status = if exchange.signatures.signed.is_some() {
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
                if allowed {
                    body = body.child(exchange.render(cx));
                }
                let hype = p.chain == "hype";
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
                let kind = if fee.kind == "exact" {
                    "Exact fee"
                } else {
                    "Maximum fee"
                };
                let mut cost = format!("{kind}  {}", native(&fee.amount, r.family, hype));
                if let Some(cap) = &fee.cap {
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
                    .child(simulation(
                        r,
                        p,
                        settings.get(&(p.name.clone(), r.family)),
                        cx,
                    ))
                    .child(label(
                        "identity",
                        format!("Plan identity\n{}", r.identity()),
                    ));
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
                    .child(div().flex_1().font_semibold().text_lg().child(title))
                    .when_some(
                        match self {
                            Self::Payment(name, _, _) => Some(name.clone()),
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

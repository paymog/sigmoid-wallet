use super::*;
use crate::backend::Kind;

pub(super) fn amount(raw: &str, scale: usize, unit: &str, base: &str) -> String {
    signed_amount(raw, "", scale, unit, base)
}

pub(super) fn signed_amount(raw: &str, sign: &str, scale: usize, unit: &str, base: &str) -> String {
    if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
        return "Invalid saved amount".into();
    }
    let value = decimal(raw, scale);
    format!("{sign}{value} {unit}  ·  {sign}{raw} {base}")
}

pub(super) fn decimal(raw: &str, scale: usize) -> String {
    let digits = format!("{raw:0>width$}", width = scale + 1);
    let (whole, fraction) = digits.split_at(digits.len() - scale);
    let fraction = fraction.trim_end_matches('0');
    let dot = if fraction.is_empty() { "" } else { "." };
    format!("{whole}{dot}{fraction}")
}

pub(super) fn utc(ms: &str) -> String {
    ms.parse::<u64>()
        .map_or_else(|_| "Unknown time".into(), |ms| utc_seconds(ms / 1000))
}

/// Days to a Gregorian date, counted from March so that leap days come last.
fn utc_seconds(seconds: u64) -> String {
    let days = seconds / 86400 + 719468;
    let (era, day) = (days / 146097, days % 146097);
    let year = (day - day / 1460 + day / 36524 - day / 146096) / 365;
    let day = day - (365 * year + year / 4 - year / 100);
    let month = (5 * day + 2) / 153;
    let date = day - (153 * month + 2) / 5 + 1;
    let (month, next) = if month < 10 {
        (month + 3, 0)
    } else {
        (month - 9, 1)
    };
    format!(
        "{:04}-{month:02}-{date:02} {:02}:{:02}:{:02} UTC",
        era * 400 + year + next,
        seconds / 3600 % 24,
        seconds / 60 % 60,
        seconds % 60
    )
}

#[cfg(test)]
#[test]
fn shows_milliseconds_as_utc() {
    for (ms, text) in [
        ("0", "1970-01-01 00:00:00 UTC"),
        ("951782399999", "2000-02-28 23:59:59 UTC"),
        ("951782400000", "2000-02-29 00:00:00 UTC"),
        ("1735689599000", "2024-12-31 23:59:59 UTC"),
        ("1740787200000", "2025-03-01 00:00:00 UTC"),
        ("4107542400000", "2100-03-01 00:00:00 UTC"),
        ("x", "Unknown time"),
    ] {
        assert_eq!(utc(ms), text);
    }
}

pub(super) fn native(raw: &str, family: Family, hype: bool) -> String {
    let (scale, unit, base) = denomination(family, hype);
    amount(raw, scale, unit, base)
}

pub(super) fn denomination(family: Family, hype: bool) -> (usize, &'static str, &'static str) {
    match family {
        Family::Bitcoin => (8, "BTC", "sat"),
        Family::Evm => (18, if hype { "HYPE" } else { "ETH" }, "wei"),
        Family::Core => (8, "HYPE", "base units"),
        Family::Solana => (9, "SOL", "lamports"),
    }
}

pub(super) fn last_checked(time: Option<&str>, unknown: &str) -> String {
    time.and_then(|s| s.parse().ok()).map_or_else(
        || unknown.to_owned(),
        |s| format!("Last checked · {}", utc_seconds(s)),
    )
}

pub(super) fn coverage(r: &Record) -> String {
    let refresh = last_checked(r.refreshed_at.as_deref(), "Refresh time unknown");
    let point = match &r.observation {
        None => "No observation is stored".to_string(),
        Some(o) => match &o.height {
            Some(h) => format!("Block {h}\n{}", o.hash),
            None => format!("Block hash  {}", o.hash),
        },
    };
    let history = if r.complete {
        "History complete".into()
    } else {
        format!(
            "History incomplete: {}",
            r.reason.as_deref().unwrap_or("Reason unknown")
        )
    };
    if r.chain == "hype" && r.observation.is_some() {
        format!("{refresh}\n{point}\nBalance read at or after this block\n{history}")
    } else {
        format!("{refresh}\n{point}\n{history}")
    }
}

fn activity(entry: &Entry, hype: bool) -> String {
    match entry {
        Entry::Unsettled {
            txid,
            state,
            rival,
            in_pool,
        } => {
            let other = rival
                .as_ref()
                .map(|s| format!("\nCompeting transaction {s}"))
                .unwrap_or_default();
            format!(
                "{state}  ·  Unconfirmed\nTransaction {txid}{other}\nWaiting at the local node: {}",
                if *in_pool { "yes" } else { "no" }
            )
        }
        Entry::Bitcoin {
            txid,
            vout,
            sats,
            address,
            depth,
            state,
            spender,
        } => {
            let spent = spender
                .as_ref()
                .map(|s| format!("\nSpent by {s}"))
                .unwrap_or_default();
            format!(
                "{state}  ·  {}\nOutput {txid}:{vout}\nAddress {address}\nConfirmations {depth}{spent}",
                native(sats, Family::Bitcoin, false)
            )
        }
        Entry::Evm {
            height,
            txid,
            sender,
            recipient,
            wei,
        } => format!(
            "Block {height}  ·  {}\nTransaction {txid}\nFrom {sender}\nTo {}",
            native(wei, Family::Evm, hype),
            recipient.as_deref().unwrap_or("Contract creation")
        ),
        Entry::Solana {
            signature,
            slot,
            status,
        } => format!("Slot {slot}  ·  {status}\nSignature {signature}"),
        Entry::Core {
            time,
            hash,
            sender,
            destination,
            amount,
        } => format!(
            "{}  ·  {}\nTransaction {hash}\nFrom {sender}\nTo {destination}\nTime {time} ms",
            utc(time),
            native(amount, Family::Core, true)
        ),
    }
}

pub(super) fn label(
    id: impl Into<gpui_kit::ElementId>,
    text: String,
) -> impl IntoElement + StyledExt {
    div()
        .id(id)
        .role(Role::Label)
        .aria_label(text.clone())
        .test_support()
        .flex_shrink_0()
        .text_sm()
        .child(text)
}

impl Shell {
    pub(super) fn choose_account(&mut self, i: usize, cx: &mut Context<Self>) {
        if self.saving {
            return;
        }
        let State::Ready(rows) = &self.state else {
            return;
        };
        let p = rows[i].clone();
        self.chosen = i;
        self.error = None;
        self.configuring = None;
        self.prompt = None;
        self.family = p.family();
        self.load_account(&p, cx);
    }

    pub(super) fn load_account(&mut self, p: &Profile, cx: &mut Context<Self>) {
        self.account = None;
        self.receiving = None;
        self.paying = None;
        self.reviewing = None;
        self.activity = false;
        self.entry = None;
        let (Ok(backend), Some(file)) = (&self.backend, &self.file) else {
            return;
        };
        let (backend, file, p, family) = (backend.clone(), file.clone(), p.clone(), self.family);
        let reply = cx.background_spawn(async move { backend.account(&file, &p, family) });
        self.snapshot_load = Some(cx.spawn(async move |this, cx| {
            let result = reply.await;
            let _ = this.update(cx, |this, cx| {
                this.account = Some(result);
                cx.notify();
            });
        }));
        cx.notify();
    }

    fn history(
        &self,
        rows: Arc<Account>,
        hype: bool,
        cx: &mut Context<Self>,
    ) -> gpui_kit::AnyElement {
        let history = &rows.snapshot.as_ref().unwrap().history;
        if let Some(index) = self.entry {
            return div()
                .id("entry-detail")
                .flex_1()
                .min_h_0()
                .overflow_y_scroll()
                .child(label("transaction", activity(&history[index], hype)))
                .into_any_element();
        }
        let shell = cx.entity().downgrade();
        uniform_list("history", history.len(), move |range, _, cx| {
            let history = &rows.snapshot.as_ref().unwrap().history;
            range
                .map(|i| {
                    #[cfg(test)]
                    RENDERED.set(RENDERED.get() + 1);
                    let shell = shell.clone();
                    let text = activity(&history[i], hype);
                    let mut lines = text.lines();
                    let first = lines.next().unwrap().to_string();
                    let second = lines.next().unwrap().to_string();
                    div()
                        .id(("entry", i))
                        .role(Role::ListItem)
                        .aria_label(text)
                        .test_support()
                        .h(px(72.))
                        .w_full()
                        .flex()
                        .flex_col()
                        .justify_center()
                        .border_t_1()
                        .border_color(cx.theme().border)
                        .cursor_pointer()
                        .hover(|s| s.bg(cx.theme().muted))
                        .child(div().truncate().font_medium().child(first))
                        .child(div().truncate().text_sm().child(second))
                        .on_click(move |_, _, cx| {
                            let _ = shell.update(cx, |this, cx| {
                                this.entry = Some(i);
                                cx.notify();
                            });
                        })
                })
                .collect::<Vec<_>>()
        })
        .flex_1()
        .min_h_0()
        .into_any_element()
    }

    pub(super) fn detail(&self, p: &Profile, cx: &mut Context<Self>) -> gpui_kit::AnyElement {
        let network = format!("{} {}", chain(&p.chain), p.network);
        let key = (p.name.clone(), self.family);
        if let Some(view) = &self.reviewing {
            return view.render(p, &self.settings, &self.confirmation, cx);
        }
        if let Some(view) = &self.paying {
            return view.render(p, self.family, &self.settings[&key], cx);
        }
        if let Some(view) = &self.receiving {
            return view.render(p, self.family, self.settings.get(&key), cx);
        }
        if let Some(target) = self.configuring {
            let token = match target {
                Target::Account => None,
                Target::Token(i) => self
                    .account
                    .as_ref()
                    .and_then(|a| a.as_ref().ok())
                    .map(|a| &a.tokens[i]),
            };
            return self.settings[&key].render(p, self.family, token, cx);
        }
        let hype = p.chain == "hype";
        let mut pane = div()
            .id("detail")
            .role(Role::Group)
            .aria_label(format!(
                "{}, {network}, {}, {}, {}",
                p.name,
                p.address,
                p.path,
                if p.selected { "Default" } else { "Not default" }
            ))
            .test_support()
            .size_full()
            .flex()
            .flex_col()
            .p_4()
            .gap_3();
        let mut title = div().flex().items_center().gap_2().flex_shrink_0().child(
            div()
                .flex_1()
                .min_w_0()
                .child(div().font_semibold().text_lg().child(p.name.clone()))
                .child(div().text_sm().child(network)),
        );
        if self.activity {
            title = title.child(
                Button::new("back")
                    .label(if self.entry.is_some() {
                        "Activity"
                    } else {
                        "Balances"
                    })
                    .on_click(cx.listener(|this, _, _, cx| {
                        if this.entry.take().is_none() {
                            this.activity = false;
                        }
                        cx.notify();
                    })),
            );
        } else if self.cancel.is_some() {
            title = title.child(Spinner::new()).child(
                Button::new("stop")
                    .label("Cancel sync")
                    .on_click(cx.listener(|this, _, _, _| {
                        if let Some(flag) = &this.cancel {
                            flag.store(true, Ordering::Relaxed);
                        }
                    })),
            );
        } else {
            if !p.selected {
                let profile = p.clone();
                title = title.child(
                    Button::new("select")
                        .small()
                        .label("Make default")
                        .on_click(cx.listener(move |this, _, _, cx| {
                            this.write(Write::Select(profile.clone()), cx)
                        })),
                );
            } else {
                title = title.child(Tag::secondary().small().child("Default"));
            }
            title = title
                .child(
                    Button::new("plans")
                        .small()
                        .label("Payments")
                        .disabled(self.account.is_none())
                        .on_click(cx.listener(|this, _, _, cx| this.review(None, None, cx))),
                )
                .child(
                    Button::new("receive")
                        .small()
                        .label("Receive")
                        .on_click(cx.listener(Self::receive)),
                )
                .child(
                    Button::new("sync")
                        .small()
                        .primary()
                        .label("Sync…")
                        .disabled(self.account.is_none())
                        .on_click(cx.listener(|this, _, window, cx| {
                            this.configure(Target::Account, window, cx)
                        })),
                );
        }
        pane = pane.child(title);
        if hype && !self.activity {
            pane = pane.child(
                div().flex().gap_2().children(
                    [
                        ("core", "HyperCore", Family::Core),
                        ("evm", "HyperEVM", Family::Evm),
                    ]
                    .map(|(id, name, family)| {
                        let p = p.clone();
                        Button::new(id)
                            .small()
                            .label(name)
                            .disabled(self.saving)
                            .when(family == self.family, |b| b.primary())
                            .on_click(cx.listener(move |this, _, _, cx| {
                                if !this.saving {
                                    this.family = family;
                                    this.load_account(&p, cx);
                                }
                            }))
                    }),
                ),
            );
        }
        if let Some(error) = self.settings.get(&key).and_then(|s| s.failure.as_ref()) {
            let text = format!("Not updated. {error}");
            pane = pane.child(
                div()
                    .id("not-updated")
                    .role(Role::Alert)
                    .aria_label(text.clone())
                    .test_support()
                    .text_color(cx.theme().danger)
                    .text_sm()
                    .child(text),
            );
        }
        let mut body = div()
            .id(("summary", self.chosen))
            .flex_1()
            .min_h_0()
            .overflow_y_scroll()
            .flex()
            .flex_col()
            .gap_3();
        match &self.account {
            None => body = body.child(Spinner::new()),
            Some(Err(e)) => {
                body = body.child(label(
                    "unreadable",
                    format!("Cannot read saved balances. {e}"),
                ))
            }
            Some(Ok(account)) => {
                if let Some(s) = &account.snapshot {
                    let scope = match self.family {
                        Family::Bitcoin => "Spendable",
                        Family::Core => "Available",
                        _ => "Balance",
                    };
                    let asset = match self.family {
                        Family::Core => "HyperCore · Saved transfers",
                        Family::Evm if hype => "HyperEVM · Top-level transfers only",
                        Family::Evm => "Saved snapshot · Top-level transfers only",
                        Family::Bitcoin => "Saved snapshot · Scanned addresses only",
                        Family::Solana => "Saved snapshot · Finalized signatures",
                    };
                    let observed = label("coverage", format!("{asset}\n{}", coverage(&s.record)));
                    if self.activity {
                        return pane
                            .child(observed)
                            .child(self.history(account.clone(), hype, cx))
                            .into_any_element();
                    }
                    body = body.child(
                        label(
                            "balance",
                            format!("{scope}  ·  {}", native(&s.balance, self.family, hype)),
                        )
                        .text_lg()
                        .font_semibold(),
                    );
                    let kind = match self.family {
                        Family::Bitcoin => Kind::Bitcoin,
                        Family::Evm => Kind::Native,
                        Family::Solana => Kind::Sol,
                        Family::Core => Kind::Spot,
                    };
                    if kind.supported(p, self.family) && !self.saving {
                        let mut actions = div().flex().gap_2().flex_shrink_0().child(
                            Button::new("pay")
                                .small()
                                .label("Pay")
                                .on_click(cx.listener(move |this, _, window, cx| {
                                    this.pay(kind, None, window, cx)
                                })),
                        );
                        if Kind::Deposit.supported(p, self.family) {
                            actions = actions.child(
                                Button::new("deposit")
                                    .small()
                                    .label("Deposit to HyperCore")
                                    .on_click(cx.listener(|this, _, window, cx| {
                                        this.pay(Kind::Deposit, None, window, cx)
                                    })),
                            );
                        }
                        body = body.child(actions);
                    }
                    if let Some(escrow) = &s.escrow {
                        body = body.child(label(
                            "escrow",
                            format!("In escrow  ·  {}", native(escrow, self.family, hype)),
                        ));
                    }
                    body = body.child(observed);
                    if s.history.is_empty() {
                        body =
                            body.child(label("no-activity", "No activity in this snapshot".into()));
                    } else {
                        body = body.child(
                            div().flex().flex_shrink_0().child(
                                Button::new("activity")
                                    .label(format!("View activity ({})", s.history.len()))
                                    .disabled(self.saving)
                                    .on_click(cx.listener(|this, _, _, cx| {
                                        this.activity = true;
                                        cx.notify();
                                    })),
                            ),
                        );
                    }
                } else {
                    body=body.child(label("no-snapshot","No snapshot yet\nNo observation is stored. Sync to check the balance and history.".into()));
                }
                for (i, t) in account.tokens.iter().enumerate() {
                    let quantity = match t.decimals.as_ref().and_then(|d| d.parse::<u8>().ok()) {
                        Some(d) => amount(&t.balance, d.into(), "tokens", "base units"),
                        None => format!("{} base units  ·  Decimals unknown", t.balance),
                    };
                    let kind = if self.family == Family::Solana {
                        "Mint"
                    } else {
                        "Contract"
                    };
                    let token_network = if hype { "HyperEVM" } else { chain(&p.chain) };
                    body = body.child(
                        label(
                            ("token", i),
                            format!(
                                "{}  ·  {token_network} {}\n{kind} ID  {}\n{quantity}\n{}",
                                t.id,
                                p.network,
                                t.record.asset,
                                coverage(&t.record)
                            ),
                        )
                        .border_t_1()
                        .border_color(cx.theme().border)
                        .pt_3(),
                    );
                    if self.family == Family::Evm
                        && let Some(snapshot) = &account.snapshot
                        && snapshot.record.observation.as_ref().map(|o| &o.hash)
                            != t.record.observation.as_ref().map(|o| &o.hash)
                    {
                        body = body.child(label(("different-block", i),
                            "The account and token blocks differ. Sync the account and refresh this token before you pay.".into()));
                    }
                    if let Some(slot) = &t.slot {
                        body = body.child(label(("slot", i), format!("Finalized slot {slot}")));
                    }
                    if let Some(error) = self
                        .settings
                        .get(&key)
                        .and_then(|s| s.token_failures.get(&t.id))
                    {
                        let text = format!("Old balance. Refresh failed. {error}");
                        body = body.child(
                            div()
                                .id(("token-error", i))
                                .role(Role::Alert)
                                .aria_label(text.clone())
                                .test_support()
                                .text_sm()
                                .flex_shrink_0()
                                .text_color(cx.theme().danger)
                                .child(text),
                        );
                    }
                    let missing = self.family == Family::Evm && account.snapshot.is_none();
                    if missing {
                        body = body.child(label(
                            ("sync-first", i),
                            "Sync this account before you refresh the token.".into(),
                        ));
                    }
                    let mut actions = div().flex().flex_wrap().gap_2().flex_shrink_0().child(
                        Button::new(("refresh-token", i))
                            .small()
                            .label(format!("Refresh {}…", t.id))
                            .disabled(missing || self.saving)
                            .on_click(cx.listener(move |this, _, window, cx| {
                                this.configure(Target::Token(i), window, cx)
                            })),
                    );
                    let kind = if self.family == Family::Solana {
                        Kind::Spl
                    } else {
                        Kind::Erc20
                    };
                    if !self.saving
                        && account.snapshot.is_some()
                        && kind.supported(p, self.family)
                        && t.identity().is_some()
                    {
                        actions = actions.child(
                            Button::new(("pay-token", i))
                                .small()
                                .label(format!("Pay {}", t.id))
                                .on_click(cx.listener(move |this, _, window, cx| {
                                    this.pay(kind, Some(i), window, cx)
                                })),
                        );
                    }
                    if !missing && !self.saving && Kind::Revoke.supported(p, self.family) {
                        actions = actions.child(
                            Button::new(("allowances", i))
                                .small()
                                .label(format!("{} allowances", t.id))
                                .on_click(cx.listener(move |this, _, window, cx| {
                                    this.allowances(i, window, cx)
                                })),
                        );
                    }
                    body = body.child(actions);
                }
            }
        }
        let bitcoin = p.chain == "btc";
        body=body.child(div().flex().flex_col().gap_2().flex_shrink_0().border_t_1().border_color(cx.theme().border).pt_3()
            .child(value(if bitcoin{"Bitcoin address for comparison only"}else{"Public address"},&p.address,cx))
            .child(value("Derivation path",&p.path,cx))
            .child(div().text_sm().child(if bitcoin{"Compare the first receive address and key fingerprints with your offline signer or device. Do not reuse this address for payments."}else{"Compare the address and path with your offline signer."})));
        pane.child(body).into_any_element()
    }
}

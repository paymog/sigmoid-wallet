use super::*;
use crate::backend::{Coin, Details, Kind, Prepare, Token};
use balances::{amount, coverage, label, native};
use gpui_kit::component::input::Paste;
use std::collections::BTreeSet;

type Text = Entity<InputState>;

pub(super) struct View {
    kind: Kind,
    token: Option<usize>,
    account: Arc<Account>,
    pub(super) revoke: Option<String>,
    plan: Text,
    recipients: Vec<(Text, Text)>,
    cap: Text,
    rate: Text,
    priority: Text,
    hash: Text,
    coins: Arc<Vec<Coin>>,
    only: BTreeSet<String>,
    loading: Option<Task<()>>,
}

pub(super) fn input(window: &mut Window, cx: &mut Context<Shell>) -> Text {
    let field = cx.new(|cx| InputState::new(window, cx));
    cx.subscribe_in(
        &field,
        window,
        |this, state, event: &InputEvent, window, cx| {
            if matches!(event, InputEvent::Change) {
                if secret(&state.read(cx).value()) {
                    state.update(cx, |s, cx| s.set_value("", window, cx));
                    this.warn(window, cx);
                } else if this.error.as_deref() != Some(WARNING) {
                    this.error = None;
                    cx.notify();
                }
            }
        },
    )
    .detach();
    field
}

impl Shell {
    pub(super) fn prepare_again(
        &mut self,
        review: &crate::backend::Review,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.reviewing = None;
        let row = &review.facts.outputs[0];
        let token = self
            .account
            .as_ref()
            .and_then(|a| a.as_ref().ok())
            .and_then(|a| {
                a.tokens.iter().position(|t| {
                    Some(&t.record.asset) == row.asset.id.as_ref()
                        && Some(&t.id) == row.asset.name.as_ref()
                        && t.identity().is_some()
                })
            });
        let kind = if row.asset.kind == "native" {
            Kind::Sol
        } else {
            Kind::Spl
        };
        let Some(scale) = row
            .asset
            .decimals
            .filter(|_| kind == Kind::Sol || token.is_some())
        else {
            self.error = Some("Sync the token before preparing another payment.".into());
            return;
        };
        self.pay(kind, token, window, cx);
        let Some(view) = &self.paying else {
            self.error = Some("Sync the account before preparing another payment.".into());
            return;
        };
        let (to, amount) = &view.recipients[0];
        for (field, value) in [
            (to, row.to.clone()),
            (amount, balances::decimal(&row.amount, scale.into())),
            (&view.cap, balances::decimal(&review.facts.fee.amount, 9)),
        ] {
            field.update(cx, |s, cx| s.set_value(value, window, cx));
        }
    }

    pub(super) fn pay(
        &mut self,
        kind: Kind,
        token: Option<usize>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let (State::Ready(rows), Some(Ok(account)), Ok(backend), Some(file)) =
            (&self.state, &self.account, &self.backend, &self.file)
        else {
            return;
        };
        let p = &rows[self.chosen];
        if self.saving || !kind.supported(p, self.family) || account.snapshot.is_none() {
            return;
        }
        let anchor = account
            .snapshot
            .as_ref()
            .and_then(|s| s.genesis.as_deref())
            .filter(|s| trusted_block(s))
            .unwrap_or("");
        self.settings
            .entry((p.name.clone(), self.family))
            .or_insert_with(|| Settings::new(p, self.family, anchor, window, cx));
        self.error = None;
        let plan = input(window, cx);
        plan.focus_handle(cx).focus(window, cx);
        let loading = if kind == Kind::Bitcoin {
            let (backend, file, p) = (backend.clone(), file.clone(), p.clone());
            let reply = cx.background_spawn(async move { backend.coins(&file, &p) });
            Some(cx.spawn(async move |this, cx| {
                let result = reply.await;
                let _ = this.update(cx, |this, cx| {
                    let Some(view) = &mut this.paying else { return };
                    view.loading = None;
                    match result {
                        Ok(coins) => view.coins = Arc::new(coins),
                        Err(e) => this.error = Some(e.to_string()),
                    }
                    cx.notify();
                });
            }))
        } else {
            None
        };
        self.paying = Some(View {
            kind,
            token,
            account: account.clone(),
            plan,
            revoke: None,
            recipients: if kind == Kind::Revoke {
                Vec::new()
            } else {
                vec![(input(window, cx), input(window, cx))]
            },
            cap: input(window, cx),
            rate: input(window, cx),
            priority: input(window, cx),
            hash: input(window, cx),
            coins: Arc::default(),
            only: BTreeSet::new(),
            loading,
        });
        cx.notify();
    }

    fn paste_payment(&mut self, event: &Paste, window: &mut Window, cx: &mut Context<Self>) {
        let Some(view) = &self.paying else { return };
        if cx
            .read_from_clipboard()
            .and_then(|v| v.text())
            .is_some_and(|s| secret(&s))
        {
            let focused = view
                .fields()
                .find(|field| field.focus_handle(cx).is_focused(window));
            if let Some(field) = focused {
                cx.stop_propagation();
                field.update(cx, |s, cx| s.set_value("", window, cx));
                self.warn(window, cx);
                return;
            }
            self.paste_sync(event, window, cx);
        }
    }

    fn save_payment(&mut self, event: &ClickEvent, window: &mut Window, cx: &mut Context<Self>) {
        let (State::Ready(rows), Some(view), Ok(backend), Some(file)) =
            (&self.state, &self.paying, &self.backend, &self.file)
        else {
            return;
        };
        if self.saving || event.click_count() != 1 || view.loading.is_some() {
            return;
        }
        let p = rows[self.chosen].clone();
        let settings = &self.settings[&(p.name.clone(), self.family)];
        let request = match view.request(settings, cx) {
            Ok(r) => r,
            Err(e) => {
                self.error = Some(e.into());
                cx.notify();
                return;
            }
        };
        self.error = None;
        self.saving = true;
        self.focus.focus(window, cx);
        let (backend, file, family) = (backend.clone(), file.clone(), self.family);
        let reply = cx.background_spawn(async move { backend.prepare(&file, &p, family, request) });
        self.load = Some(cx.spawn(async move |this, cx| {
            let result = reply.await;
            let _ = this.update(cx, |this, cx| {
                this.saving = false;
                match result {
                    Ok(plan) => this.review(Some(plan), None, cx),
                    Err(e) => this.error = Some(e.to_string()),
                }
                cx.notify();
            });
        }));
        cx.notify();
    }

    fn freeze(&mut self, index: usize, cx: &mut Context<Self>) {
        let (State::Ready(rows), Some(view), Ok(backend), Some(file)) =
            (&self.state, &self.paying, &self.backend, &self.file)
        else {
            return;
        };
        if self.saving || view.only.contains(&view.coins[index].point) {
            return;
        }
        let (backend, file, p, coins) = (
            backend.clone(),
            file.clone(),
            rows[self.chosen].clone(),
            view.coins.clone(),
        );
        self.saving = true;
        self.error = None;
        let reply = cx.background_spawn(async move {
            backend.freeze(&file, &p, &coins[index])?;
            let account = backend.account(&file, &p, Family::Bitcoin)?;
            Ok::<_, Error>((account, backend.coins(&file, &p)?))
        });
        self.load = Some(cx.spawn(async move |this, cx| {
            let result = reply.await;
            let _ = this.update(cx, |this, cx| {
                this.saving = false;
                if let Some(view) = &mut this.paying {
                    match result {
                        Ok((account, coins)) => {
                            this.account = Some(Ok(account.clone()));
                            view.account = account;
                            view.coins = Arc::new(coins);
                        }
                        Err(e) => this.error = Some(e.to_string()),
                    }
                }
                cx.notify();
            });
        }));
        cx.notify();
    }
}

impl View {
    fn fields(&self) -> impl Iterator<Item = &Text> {
        [
            &self.plan,
            &self.cap,
            &self.rate,
            &self.priority,
            &self.hash,
        ]
        .into_iter()
        .chain(self.recipients.iter().flat_map(|(a, b)| [a, b]))
    }
    fn token(&self) -> Option<&Token> {
        self.token.map(|i| &self.account.tokens[i])
    }
    fn request(&self, settings: &Settings, cx: &App) -> Result<Prepare, &'static str> {
        if self.fields().any(|field| secret(&field.read(cx).value())) {
            return Err(WARNING);
        }
        let get = |field: &Text| field.read(cx).value().trim().to_owned();
        let plan = get(&self.plan);
        if plan.is_empty()
            || plan.len() > 64
            || !plan
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
        {
            return Err("Use 1–64 letters, digits, hyphens or underscores for the plan name.");
        }
        let recipients = if let Some(spender) = &self.revoke {
            vec![(spender.clone(), "0".into())]
        } else {
            self.recipients
                .iter()
                .map(|(to, value)| (get(to), get(value)))
                .collect::<Vec<_>>()
        };
        if recipients
            .iter()
            .any(|(to, v)| v.is_empty() || (self.kind != Kind::Deposit && to.is_empty()))
        {
            return Err("Enter the recipient and amount for each payment.");
        }
        let cap = get(&self.cap);
        if cap.is_empty() {
            return Err("Enter the fee limit.");
        }
        let token = if self.kind == Kind::Revoke {
            self.token().map(Token::saved_id)
        } else {
            self.token().and_then(Token::identity)
        };
        let details = match self.kind {
            Kind::Bitcoin => Details::Bitcoin {
                cookie: settings.cookie_path()?,
                rate: get(&self.rate),
                only: self.only.iter().cloned().collect(),
            },
            Kind::Native | Kind::Erc20 | Kind::Deposit | Kind::Revoke => Details::Evm {
                priority: get(&self.priority),
                price: get(&self.rate),
                token,
            },
            Kind::Sol | Kind::Spl => Details::Solana {
                blockhash: get(&self.hash),
                token,
            },
            Kind::Spot => {
                if cap != "0" {
                    return Err("Spot transfers have no fee. Enter 0.");
                }
                Details::Spot
            }
        };
        Ok(Prepare {
            kind: self.kind,
            plan,
            port: settings.port(cx)?,
            recipients,
            cap,
            details,
        })
    }

    fn coin_list(&self, cx: &mut Context<Shell>) -> gpui_kit::AnyElement {
        if self.loading.is_some() {
            return Spinner::new().into_any_element();
        }
        if self.coins.is_empty() {
            return div()
                .child("No unspent outputs. Sync to check for funds.")
                .into_any_element();
        }
        let coins = self.coins.clone();
        let shell = cx.entity().downgrade();
        uniform_list("coins", coins.len(), move |range, _, cx| {
            range
                .map(|i| {
                    let coin = &coins[i];
                    let selected = shell
                        .upgrade()
                        .and_then(|s| {
                            s.read(cx)
                                .paying
                                .as_ref()
                                .map(|v| v.only.contains(&coin.point))
                        })
                        .unwrap_or(false);
                    let toggle = shell.clone();
                    let freeze = shell.clone();
                    div()
                        .flex()
                        .flex_col()
                        .h(px(68.))
                        .justify_center()
                        .gap_1()
                        .child(
                            label(("outpoint", i), coin.point.clone())
                                .font_family(cx.theme().mono_font_family.clone()),
                        )
                        .child(
                            div()
                                .flex()
                                .items_center()
                                .gap_2()
                                .child(
                                    div()
                                        .flex_1()
                                        .text_sm()
                                        .child(format!("{} sat · {}", coin.sats, coin.state)),
                                )
                                .child(
                                    Button::new(("choose", i))
                                        .small()
                                        .disabled(coin.state != "confirmed")
                                        .label(if selected { "Remove" } else { "Use input" })
                                        .on_click(move |_, _, cx| {
                                            let _ = toggle.update(cx, |s, cx| {
                                                if let Some(view) = &mut s.paying {
                                                    let point = &view.coins[i].point;
                                                    if !view.only.remove(point) {
                                                        view.only.insert(point.clone());
                                                    }
                                                    cx.notify();
                                                }
                                            });
                                        }),
                                )
                                .child(
                                    Button::new(("freeze", i))
                                        .small()
                                        .disabled(
                                            selected
                                                || !matches!(
                                                    coin.state.as_str(),
                                                    "confirmed" | "frozen"
                                                ),
                                        )
                                        .label(if coin.state == "frozen" {
                                            "Unfreeze"
                                        } else {
                                            "Freeze"
                                        })
                                        .on_click(move |_, _, cx| {
                                            let _ = freeze.update(cx, |s, cx| s.freeze(i, cx));
                                        }),
                                ),
                        )
                })
                .collect::<Vec<_>>()
        })
        .h(px(144.))
        .into_any_element()
    }

    pub(super) fn render(
        &self,
        p: &Profile,
        family: Family,
        settings: &Settings,
        cx: &mut Context<Shell>,
    ) -> gpui_kit::AnyElement {
        let hype = p.chain == "hype";
        let title = if self.kind == Kind::Revoke {
            "Revoke allowance"
        } else if self.kind == Kind::Deposit {
            "Deposit to your HyperCore account"
        } else {
            "Pay"
        };
        let mut pane = div()
            .size_full()
            .flex()
            .flex_col()
            .p_4()
            .gap_3()
            .capture_action(cx.listener(Shell::paste_payment))
            .capture_key_down(|e, _, cx| {
                if e.is_held && matches!(e.keystroke.key.as_str(), "enter" | "space") {
                    cx.stop_propagation();
                }
            })
            .child(
                div()
                    .flex()
                    .justify_between()
                    .items_center()
                    .child(div().font_semibold().text_lg().child(format!(
                        "{title} · {} · {}",
                        p.name,
                        network_name(p, family)
                    )))
                    .child(Button::new("back").label("Balances").on_click(cx.listener(
                        |this, _, window, cx| {
                            let State::Ready(rows) = &this.state else {
                                return;
                            };
                            let p = rows[this.chosen].clone();
                            this.error = None;
                            this.prompt = None;
                            this.focus.focus(window, cx);
                            this.load_account(&p, cx);
                        },
                    ))),
            );
        let snapshot = self.account.snapshot.as_ref().unwrap();
        let mut body = div().flex().flex_col().gap_2().child(label(
            "funds",
            format!(
                "Last sync · {}\n{}",
                native(&snapshot.balance, family, hype),
                coverage(&snapshot.record)
            ),
        ));
        if let Some(t) = self.token() {
            if let Some(spender) = &self.revoke {
                body = body.child(label(
                    "asset",
                    format!(
                        "{} · Contract {}\nSpender {spender}\nNew allowance  0 base units",
                        t.id, t.contract
                    ),
                ));
            } else {
                let scale = t.decimals.as_ref().unwrap().parse::<u8>().unwrap();
                body = body.child(label(
                    "asset",
                    format!(
                        "{} · {} · {scale} decimals\n{}\n{}",
                        t.id,
                        t.record.asset,
                        amount(&t.balance, scale.into(), "tokens", "units"),
                        coverage(&t.record)
                    ),
                ));
            }
            if let Some(error) = settings.token_failures.get(&t.id) {
                body = body.child(
                    label("old-token", format!("Old balance. Refresh failed. {error}"))
                        .text_color(cx.theme().danger),
                );
            }
        }
        if let Some(e) = &settings.failure {
            body = body.child(
                label("stale", format!("Last sync failed. {e}")).text_color(cx.theme().danger),
            )
        }
        let row = || div().flex().items_center().gap_2().flex_shrink_0();
        body = body.child(
            row()
                .child(form::field("plan", "Plan name", &self.plan))
                .child(settings.port_field()),
        );
        let unit = match self.kind {
            Kind::Bitcoin => "Amount · BTC",
            Kind::Erc20 | Kind::Spl => "Amount · tokens",
            Kind::Sol => "Amount · SOL",
            Kind::Native if !hype => "Amount · ETH",
            _ => "Amount · HYPE",
        };
        for (i, (to, value)) in self.recipients.iter().enumerate() {
            let mut recipient = row();
            if self.kind != Kind::Deposit {
                recipient = recipient.child(form::field(
                    ("to", i),
                    if self.kind == Kind::Spl {
                        "Recipient owner"
                    } else {
                        "Recipient address"
                    },
                    to,
                ));
            }
            recipient = recipient.child(form::field(("amount", i), unit, value));
            if i > 0 {
                recipient =
                    recipient.child(Button::new(("remove", i)).small().label("Remove").on_click(
                        cx.listener(move |s, _, _, cx| {
                            if let Some(v) = &mut s.paying {
                                v.recipients.remove(i);
                                cx.notify();
                            }
                        }),
                    ))
            }
            body = body.child(recipient);
        }
        match family {
            Family::Bitcoin => {
                body = body
                    .child(
                        row()
                            .child(
                                Button::new("another")
                                    .small()
                                    .label("Add recipient")
                                    .on_click(cx.listener(|s, _, window, cx| {
                                        if let Some(v) = &mut s.paying {
                                            let to = input(window, cx);
                                            to.focus_handle(cx).focus(window, cx);
                                            v.recipients.push((to, input(window, cx)));
                                            cx.notify();
                                        }
                                    })),
                            )
                            .child(settings.cookie_field(cx)),
                    )
                    .child(
                        row()
                            .child(form::field("rate", "Rate · sat/vB", &self.rate))
                            .child(form::field("cap", "Maximum total fee · sat", &self.cap)),
                    )
                    .child(label(
                        "change",
                        format!(
                            "{} · Change returns to this wallet's internal branch.",
                            if self.only.is_empty() {
                                "Automatic input selection".into()
                            } else {
                                format!("Use only selected inputs ({})", self.only.len())
                            }
                        ),
                    ))
                    .child(self.coin_list(cx));
            }
            Family::Evm => {
                body = body.child(
                    row()
                        .child(form::field("priority", "Priority · gwei", &self.priority))
                        .child(form::field("rate", "Maximum price · gwei", &self.rate))
                        .child(form::field(
                            "cap",
                            if p.chain == "base" {
                                "Maximum execution fee · ETH"
                            } else if hype {
                                "Maximum total fee · HYPE"
                            } else {
                                "Maximum total fee · ETH"
                            },
                            &self.cap,
                        )),
                )
            }
            Family::Solana => {
                body = body.child(
                    row()
                        .child(form::field("hash", "Trusted public blockhash", &self.hash))
                        .child(form::field(
                            "cap",
                            "Maximum fee incl. rent · SOL",
                            &self.cap,
                        )),
                )
            }
            Family::Core => {
                body = body.child(row().child(form::field(
                    "cap",
                    "Maximum fee · enter 0 HYPE for a spot transfer",
                    &self.cap,
                )))
            }
        }
        pane = pane.child(
            div()
                .id("payment")
                .flex_1()
                .min_h_0()
                .overflow_y_scroll()
                .child(body),
        );
        pane.child(
            row()
                .justify_between()
                .child(div().text_sm().child("Creates an unsigned plan only."))
                .child(
                    Button::new("prepare")
                        .primary()
                        .disabled(self.loading.is_some())
                        .label("Save plan")
                        .on_click(cx.listener(Shell::save_payment)),
                ),
        )
        .into_any_element()
    }
}

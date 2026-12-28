use super::*;
use crate::backend::{Allowance, Kind};

pub(in crate::shell) struct Allowances {
    index: usize,
    account: Arc<Account>,
    spender: Entity<InputState>,
    rows: Vec<Allowance>,
}

pub(super) fn quantity(raw: &str, decimals: Option<u8>) -> String {
    match decimals {
        Some(d) => amount(raw, d.into(), "tokens", "base units"),
        None => format!("{raw} base units"),
    }
}

impl Shell {
    pub(in crate::shell) fn allowances(
        &mut self,
        index: usize,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.payment_settings(window, cx);
        let Some(Ok(account)) = &self.account else {
            return;
        };
        let spender = pay::input(window, cx);
        spender.focus_handle(cx).focus(window, cx);
        self.reviewing = Some(View::Allowances(Allowances {
            index,
            account: account.clone(),
            spender,
            rows: Vec::new(),
        }));
        self.read_allowances(None, cx);
    }

    fn check_spender(&mut self, event: &ClickEvent, _: &mut Window, cx: &mut Context<Self>) {
        if self.saving || event.click_count() != 1 {
            return;
        }
        let Some(View::Allowances(view)) = &self.reviewing else {
            return;
        };
        let spender = view.spender.read(cx).value().trim().to_owned();
        let Some(settings) = self.current_settings() else {
            return;
        };
        match settings.port(cx) {
            Ok(port) => self.read_allowances(Some((port, spender)), cx),
            Err(e) => {
                self.error = Some(e.into());
                cx.notify();
            }
        }
    }

    fn read_allowances(&mut self, check: Option<(String, String)>, cx: &mut Context<Self>) {
        let (State::Ready(profiles), Some(View::Allowances(view)), Ok(backend), Some(db)) =
            (&self.state, &self.reviewing, &self.backend, &self.file)
        else {
            return;
        };
        let (p, backend, db, account, index) = (
            profiles[self.chosen].clone(),
            backend.clone(),
            db.clone(),
            view.account.clone(),
            view.index,
        );
        self.error = None;
        self.saving = check.is_some();
        let view = self.reviewing.replace(View::Loading);
        let reply =
            cx.background_spawn(async move { backend.allowances(&db, &p, &account, index, check) });
        self.snapshot_load = Some(cx.spawn(async move |this, cx| {
            let result = reply.await;
            let _ = this.update(cx, |this, cx| {
                let checking = this.saving;
                this.saving = false;
                if let Some(View::Allowances(mut view)) = view {
                    this.reviewing = Some(match result {
                        Ok(rows) => {
                            view.rows = rows;
                            View::Allowances(view)
                        }
                        Err(e) if checking => {
                            this.error = Some(format!(
                                "Check failed. Saved allowances are still shown. {e}"
                            ));
                            View::Allowances(view)
                        }
                        Err(e) => View::Refused(e),
                    });
                }
                cx.notify();
            });
        }));
        cx.notify();
    }
}

impl Allowances {
    pub(super) fn render(
        &self,
        settings: &Settings,
        cx: &mut Context<Shell>,
    ) -> impl IntoElement + use<> {
        let token = &self.account.tokens[self.index];
        let decimals = token.decimals.as_ref().and_then(|d| d.parse().ok());
        let mut body = div()
            .flex()
            .flex_col()
            .flex_shrink_0()
            .gap_2()
            .capture_key_down(|e, _, cx| {
                if e.is_held && matches!(e.keystroke.key.as_str(), "enter" | "space") {
                    cx.stop_propagation();
                }
            })
            .child(label(
                "allowance-token",
                format!(
                    "{} · Contract {}\nOnly spenders you have checked are shown.",
                    token.id, token.contract
                ),
            ))
            .child(settings.port_field())
            .child(
                div()
                    .flex()
                    .gap_2()
                    .items_end()
                    .child(form::field("spender", "Spender address", &self.spender))
                    .child(
                        Button::new("check-spender")
                            .primary()
                            .label("Check spender")
                            .on_click(cx.listener(Shell::check_spender)),
                    ),
            );
        if self.rows.is_empty() {
            body = body.child(label(
                "no-allowances",
                "You have not checked a spender yet.".into(),
            ));
        }
        for (i, a) in self.rows.iter().enumerate() {
            let flags = match (a.unlimited, a.stale) {
                (true, true) => "Unlimited · Stale · ",
                (true, false) => "Unlimited · ",
                (false, true) => "Stale · ",
                _ => "",
            };
            let index = self.index;
            let spender = a.spender.clone();
            let checked = balances::last_checked(Some(&a.refreshed_at), "Unknown check time");
            body = body.child(
                div()
                    .flex()
                    .flex_col()
                    .gap_1()
                    .border_t_1()
                    .border_color(cx.theme().border)
                    .pt_2()
                    .child(label(
                        ("allowance", i),
                        format!("Spender {}\n{}", a.spender, quantity(&a.amount, decimals)),
                    ))
                    .child(
                        div()
                            .flex()
                            .flex_wrap()
                            .items_center()
                            .justify_between()
                            .gap_1()
                            .child(
                                label(("checked-spender", i), format!("{flags}{checked}"))
                                    .when(a.stale, |s| s.text_color(cx.theme().danger)),
                            )
                            .when(a.amount != "0", |d| {
                                d.child(
                                    Button::new(("revoke", i))
                                        .small()
                                        .label("Revoke…")
                                        .accessibility_label(format!(
                                            "Revoke {} allowance for {}",
                                            token.id, a.spender
                                        ))
                                        .on_click(cx.listener(move |s, _, window, cx| {
                                            s.reviewing = None;
                                            s.pay(Kind::Revoke, Some(index), window, cx);
                                            if let Some(view) = &mut s.paying {
                                                view.revoke = Some(spender.clone());
                                            }
                                        })),
                                )
                            }),
                    ),
            );
        }
        body
    }
}

use super::*;
use crate::backend::{ChangeRequest, Node, UNKNOWN};
use std::time::Duration;

pub(in crate::shell) struct Status {
    pub(super) saved: Arc<Outcome>,
    note: Option<String>,
    signed: Option<Arc<str>>,
    change: Option<Fees>,
}

struct Fees {
    action: String,
    plan: Entity<InputState>,
    priority: Entity<InputState>,
    rate: Entity<InputState>,
    cap: Entity<InputState>,
}

fn node(settings: &Settings, family: Family, cx: &App) -> Result<Node, &'static str> {
    Ok(Node {
        port: settings.port(cx)?,
        cookie: (family == Family::Bitcoin)
            .then(|| settings.cookie_path())
            .transpose()?,
    })
}

impl Status {
    fn new(saved: Outcome) -> Self {
        Self {
            saved: Arc::new(saved),
            note: None,
            signed: None,
            change: None,
        }
    }
    pub(super) fn render(
        &self,
        settings: &Settings,
        p: &Profile,
        cx: &mut Context<Shell>,
    ) -> impl IntoElement + use<> {
        let s = &self.saved;
        let family = s.family(p);
        let mut body = div().flex().flex_col().gap_3().flex_shrink_0();
        if let Some(note) = &self.note {
            body = body.child(label("notice", note.clone()).text_color(cx.theme().danger));
        }
        body = body
            .child(
                label("outcome", format!("{} · {}", s.name, s.outcome))
                    .font_semibold()
                    .text_lg(),
            )
            .child(label("detail-status", s.detail.clone()))
            .child(label(
                "checked",
                balances::last_checked(
                    s.checked_at.as_deref(),
                    "Saved status. Last check time unknown.",
                ),
            ));
        if let Some(a) = &s.allowance {
            let status = a.status.as_deref().unwrap_or("not verified");
            let decimals = a.token.as_ref().and_then(|t| t.scale.parse().ok());
            let target = allowances::quantity(&a.target, decimals);
            let observed = a
                .observed
                .as_ref()
                .map_or_else(|| "unknown".into(), |n| allowances::quantity(n, decimals));
            let text = format!(
                "Allowance · {status}\n{} · Spender {}\nRequested {target}\nObserved {observed}",
                a.asset, a.spender
            );
            body = body.child(
                label("allowance-result", text)
                    .when(matches!(status, "unknown" | "different" | "failed"), |s| {
                        s.text_color(cx.theme().danger)
                    }),
            );
        }
        if !s.txid.is_empty() {
            body = body.child(label("transaction", format!("Transaction\n{}", s.txid)));
        }
        for (i, other) in s.related.iter().enumerate() {
            body = body.child(label(
                ("related", i),
                format!("{} · {} · {}", other.name, other.kind, other.outcome),
            ));
        }
        if s.outcome == "unsent" {
            return body;
        }
        body = body.child(settings.port_field());
        if let Some(f) = &self.change {
            let warning = match f.action.as_str() {
                "child_fee" => "This payment spends pending change. The parent may confirm first.",
                "cancel" => {
                    "The original payment can still confirm first. A successful cancellation costs a fee."
                }
                _ => "The original payment can still confirm first.",
            };
            body = body
                .child(label(
                    "race",
                    format!("{warning} Review and sign the new plan separately."),
                ))
                .child(form::field("plan", "New plan name", &f.plan));
            if family == Family::Bitcoin {
                body = body.child(settings.cookie_field(cx));
                let child = f.action == "child_fee";
                if child {
                    body = body.child(form::field(
                        "vout",
                        "Pending change output number",
                        &f.priority,
                    ));
                }
                body = body
                    .child(form::field(
                        "rate",
                        if child {
                            "Child fee · sat"
                        } else {
                            "New fee · sat"
                        },
                        &f.rate,
                    ))
                    .child(form::field(
                        "cap",
                        if child {
                            "Maximum combined fee · sat"
                        } else {
                            "Maximum fee · sat"
                        },
                        &f.cap,
                    ));
            } else {
                body = body
                    .child(form::field("priority", "Priority · gwei", &f.priority))
                    .child(form::field("rate", "Maximum price · gwei", &f.rate))
                    .child(form::field(
                        "cap",
                        if p.chain == "base" {
                            "Maximum execution fee · ETH"
                        } else if p.chain == "hype" {
                            "Maximum total fee · HYPE"
                        } else {
                            "Maximum total fee · ETH"
                        },
                        &f.cap,
                    ));
            }
            return body.child(
                Button::new("change-fee")
                    .label("Prepare new plan")
                    .primary()
                    .on_click(cx.listener(Shell::change_fee)),
            );
        }
        if family == Family::Bitcoin {
            body = body.child(settings.bitcoin_fields(cx));
        }
        let mut buttons = div().flex().flex_wrap().gap_2().child(
            Button::new("refresh")
                .label("Refresh")
                .primary()
                .on_click(cx.listener(Shell::refresh_payment)),
        );
        for (action, text) in [
            ("retry", "Retry"),
            ("speed_up", "Speed up"),
            ("cancel", "Cancel payment"),
            ("bump", "Bump fee"),
            ("child_fee", "Child fee"),
            ("new_plan", "Prepare again"),
        ] {
            if s.allows(action) {
                buttons = buttons.child(Button::new(action).label(text).on_click(
                    cx.listener(move |this, _, window, cx| this.payment_action(action, window, cx)),
                ));
            }
        }
        body.child(buttons)
    }
}

impl Shell {
    pub(super) fn payment_settings(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let State::Ready(rows) = &self.state else {
            return;
        };
        let p = &rows[self.chosen];
        let mut init = |family| {
            self.settings
                .entry((p.name.clone(), family))
                .or_insert_with(|| Settings::new(p, family, "", window, cx));
        };
        init(p.family());
        if p.chain == "hype" {
            init(Family::Evm);
        }
    }

    pub(super) fn open_status(&mut self, name: String, cx: &mut Context<Self>) {
        let (State::Ready(rows), Ok(backend), Some(db)) = (&self.state, &self.backend, &self.file)
        else {
            return;
        };
        let (p, backend, db) = (rows[self.chosen].clone(), backend.clone(), db.clone());
        self.reviewing = Some(View::Loading);
        let reply = cx.background_spawn(async move { backend.outcome(&db, &p, &name) });
        self.snapshot_load = Some(cx.spawn(async move |this, cx| {
            let result = reply.await;
            let _ = this.update(cx, |this, cx| {
                this.reviewing = Some(match result {
                    Ok(s) => View::Status(Box::new(Status::new(s))),
                    Err(e) => View::Refused(e),
                });
                cx.notify();
            });
        }));
        cx.notify();
    }

    pub(super) fn confirm_payment(
        &mut self,
        event: &ClickEvent,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let Some(View::Payment(_, _, e)) = &mut self.reviewing else {
            return;
        };
        if self.saving || e.busy || event.click_count() != 1 || e.signatures.signed.is_none() {
            return;
        }
        e.confirming = true;
        self.confirmation = ScrollHandle::new();
        self.confirmation.scroll_to_bottom();
        self.error = None;
        self.focus.focus(window, cx);
        cx.notify();
    }
    pub(super) fn cancel_payment(
        &mut self,
        _: &ClickEvent,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if let Some(View::Payment(_, _, e)) = &mut self.reviewing {
            e.confirming = false;
            e.pending = None;
            cx.notify();
        }
    }
    pub(super) fn send_payment(
        &mut self,
        event: &ClickEvent,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let (Some(View::Payment(_, r, e)), State::Ready(rows)) = (&mut self.reviewing, &self.state)
        else {
            return;
        };
        if self.saving || !e.confirming {
            return;
        }
        if e.pending.take().is_some() || event.click_count() != 1 {
            return;
        }
        let settings = &self.settings[&(rows[self.chosen].name.clone(), r.family)];
        let destination = node(settings, r.family, cx);
        // A second activation cancels the first, including keyboard repeats.
        let delay = cx.background_executor().timer(Duration::from_millis(600));
        e.pending = Some(cx.spawn(async move |this, cx| {
            delay.await;
            let _ = this.update(cx, |this, cx| this.submit_payment(destination, cx));
        }));
    }
    fn submit_payment(&mut self, destination: Result<Node, &'static str>, cx: &mut Context<Self>) {
        let (Some(View::Payment(name, r, e)), State::Ready(rows), Ok(backend), Some(db)) =
            (&mut self.reviewing, &self.state, &self.backend, &self.file)
        else {
            return;
        };
        if self.saving || !e.confirming || !r.allowed(r.identity(), e.retry) {
            return;
        }
        e.pending = None;
        let p = rows[self.chosen].clone();
        let node = match destination {
            Ok(n) => n,
            Err(err) => {
                self.error = Some(err.into());
                cx.notify();
                return;
            }
        };
        let Some(signed) = e.signatures.signed.clone() else {
            return;
        };
        let (name, plan, backend, db) = (
            name.clone(),
            r.facts.plan.clone(),
            backend.clone(),
            db.clone(),
        );
        self.saving = true;
        self.error = None;
        e.confirming = false;
        let review = self.reviewing.replace(View::Loading);
        let reply = cx.background_spawn(async move {
            let result = backend.submit(&db, &p, &plan, node, signed.clone());
            match backend.outcome(&db, &p, &name) {
                Ok(s)
                    if s.identity == plan.identity
                        && s.outcome == "unsent"
                        && result == Err(UNKNOWN) =>
                {
                    None
                }
                Ok(s) if s.identity == plan.identity => {
                    let mut view = Status::new(s);
                    if view.saved.allows("retry") {
                        view.signed = Some(signed);
                    }
                    view.note = result.err().map(str::to_owned);
                    Some(View::Status(Box::new(view)))
                }
                _ => Some(View::Refused(Error::Write(
                    result.err().unwrap_or(UNKNOWN).into(),
                ))),
            }
        });
        self.load = Some(cx.spawn(async move |this, cx| {
            let result = reply.await;
            let _ = this.update(cx, |this, cx| {
                this.saving = false;
                if result.is_none() {
                    this.error = Some("The payment was not sent. Check the node and port.".into());
                }
                this.reviewing = result.or(review);
                cx.notify();
            });
        }));
        cx.notify();
    }

    fn refresh_payment(&mut self, _: &ClickEvent, _: &mut Window, cx: &mut Context<Self>) {
        let (Some(View::Status(s)), State::Ready(rows), Ok(backend), Some(db)) =
            (&mut self.reviewing, &self.state, &self.backend, &self.file)
        else {
            return;
        };
        if self.saving {
            return;
        }
        let p = rows[self.chosen].clone();
        let family = s.saved.family(&p);
        let settings = &self.settings[&(p.name.clone(), family)];
        let request = if family == Family::Bitcoin {
            settings
                .request(family, cx)
                .map(|(port, scan)| (port, Some(scan)))
        } else {
            settings.port(cx).map(|port| (port, None))
        };
        let (port, scan) = match request {
            Ok(n) => n,
            Err(e) => {
                self.error = Some(e.into());
                cx.notify();
                return;
            }
        };
        let (saved, backend, db) = (s.saved.clone(), backend.clone(), db.clone());
        self.saving = true;
        self.error = None;
        let reply = cx.background_spawn(async move {
            backend.refresh(&db, &p, &saved, &port, scan)?;
            backend.outcome(&db, &p, &saved.name)
        });
        self.load = Some(cx.spawn(async move |this, cx| {
            let result = reply.await;
            let _ = this.update(cx, |this, cx| {
                this.saving = false;
                if let Some(View::Status(s)) = &mut this.reviewing {
                    match result {
                        Ok(updated) if updated.identity == s.saved.identity => {
                            if !updated.allows("retry") {
                                s.signed = None;
                            }
                            s.saved = Arc::new(updated);
                            s.note = None;
                        }
                        Ok(_) => {
                            this.reviewing =
                                Some(View::Refused(Error::Write("The payment changed.".into())))
                        }
                        Err(e) => {
                            s.note = Some(format!(
                                "Refresh failed. Showing the last saved status. {e}"
                            ))
                        }
                    }
                }
                cx.notify();
            });
        }));
        cx.notify();
    }
    fn payment_action(&mut self, action: &str, window: &mut Window, cx: &mut Context<Self>) {
        let (Some(View::Status(s)), State::Ready(rows), Ok(backend), Some(db)) =
            (&mut self.reviewing, &self.state, &self.backend, &self.file)
        else {
            return;
        };
        if !s.saved.allows(action) || self.saving {
            return;
        }
        self.error = None;
        if !matches!(action, "retry" | "new_plan") {
            s.change = Some(Fees {
                action: action.into(),
                plan: pay::input(window, cx),
                priority: pay::input(window, cx),
                rate: pay::input(window, cx),
                cap: pay::input(window, cx),
            });
            cx.notify();
            return;
        }
        let (saved, p, backend, db) = (
            s.saved.clone(),
            rows[self.chosen].clone(),
            backend.clone(),
            db.clone(),
        );
        let retry = action == "retry";
        let signed = s.signed.take();
        let reply = cx.background_spawn(async move {
            backend
                .review(&db, &p, &saved.name, Some(&saved.identity), None)
                .map(|r| (saved, r))
        });
        self.reviewing = Some(View::Loading);
        self.snapshot_load = Some(cx.spawn_in(window, async move |this, cx| {
            let result = reply.await;
            let _ = this.update_in(cx, |this, window, cx| {
                match result {
                    Err(e) => this.reviewing = Some(View::Refused(e)),
                    Ok((saved, r)) if retry => {
                        let mut e = Exchange::default();
                        e.retry = true;
                        e.signatures.signed = signed;
                        this.reviewing =
                            Some(View::Payment(saved.name.clone(), Box::new(r), Box::new(e)));
                    }
                    Ok((_, r)) => this.prepare_again(&r, window, cx),
                }
                cx.notify();
            });
        }));
        cx.notify();
    }
    fn change_fee(&mut self, event: &ClickEvent, _: &mut Window, cx: &mut Context<Self>) {
        let (Some(View::Status(s)), State::Ready(rows), Ok(backend), Some(db)) =
            (&self.reviewing, &self.state, &self.backend, &self.file)
        else {
            return;
        };
        let Some(f) = &s.change else { return };
        if self.saving || event.click_count() != 1 {
            return;
        }
        let p = rows[self.chosen].clone();
        let family = s.saved.family(&p);
        let node = match node(&self.settings[&(p.name.clone(), family)], family, cx) {
            Ok(n) => n,
            Err(e) => {
                self.error = Some(e.into());
                cx.notify();
                return;
            }
        };
        let get = |v: &Entity<InputState>| v.read(cx).value().trim().to_owned();
        let req = ChangeRequest {
            action: f.action.clone(),
            plan: get(&f.plan),
            node,
            priority: get(&f.priority),
            rate: get(&f.rate),
            cap: get(&f.cap),
        };
        let (saved, backend, db) = (s.saved.clone(), backend.clone(), db.clone());
        self.saving = true;
        self.error = None;
        let reply =
            cx.background_spawn(async move { backend.change_payment(&db, &p, &saved, req) });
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
}

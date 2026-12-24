use super::*;
use crate::backend::Token;
use gpui_kit::component::input::Paste;

#[derive(Clone, Copy)]
pub(super) enum Target {
    Account,
    Token(usize),
}

struct Field {
    id: &'static str,
    label: &'static str,
    input: Entity<InputState>,
}

pub(super) struct Settings {
    fields: Vec<Field>,
    pub cookie: Option<PathBuf>,
    pub failure: Option<String>,
    pub token_failures: HashMap<String, String>,
    pub reserved: Option<(String, String, Rc<receive::Destination>)>,
}

fn private(id: &str, value: &str) -> bool {
    secret(value) && !(id == "block" && trusted_block(value))
}

impl Shell {
    pub(super) fn current_settings(&mut self) -> Option<&mut Settings> {
        let State::Ready(rows) = &self.state else {
            return None;
        };
        self.settings
            .get_mut(&(rows[self.chosen].name.clone(), self.family))
    }

    pub(super) fn configure(
        &mut self,
        target: Target,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if self.saving {
            return;
        }
        let State::Ready(rows) = &self.state else {
            return;
        };
        let p = &rows[self.chosen];
        let key = (p.name.clone(), self.family);
        let anchor = self
            .account
            .as_ref()
            .and_then(|r| r.as_ref().ok())
            .and_then(|a| a.snapshot.as_ref())
            .and_then(|s| s.genesis.as_deref())
            .filter(|s| trusted_block(s))
            .unwrap_or("");
        let settings = self
            .settings
            .entry(key)
            .or_insert_with(|| Settings::new(p, self.family, anchor, window, cx));
        settings.fields[0].input.focus_handle(cx).focus(window, cx);
        self.error = None;
        self.configuring = Some(target);
        cx.notify();
    }

    pub(super) fn paste_sync(&mut self, _: &Paste, window: &mut Window, cx: &mut Context<Self>) {
        let Some(text) = cx.read_from_clipboard().and_then(|item| item.text()) else {
            return;
        };
        if let Some(settings) = self.current_settings() {
            for field in &settings.fields {
                if field.input.focus_handle(cx).is_focused(window) && private(field.id, &text) {
                    cx.stop_propagation();
                    field.input.update(cx, |s, cx| s.set_value("", window, cx));
                    self.warn(window, cx);
                    return;
                }
            }
        }
    }

    fn start(&mut self, event: &ClickEvent, window: &mut Window, cx: &mut Context<Self>) {
        if self.saving || event.click_count() != 1 {
            return;
        }
        let (State::Ready(rows), Ok(backend), Some(file)) =
            (&self.state, &self.backend, &self.file)
        else {
            return;
        };
        let p = rows[self.chosen].clone();
        let settings = &self.settings[&(p.name.clone(), self.family)];
        let mut token_id = None;
        let request = match self.configuring {
            None => return,
            Some(Target::Account) => settings.request(self.family, cx),
            Some(Target::Token(index)) => {
                let Some(Ok(account)) = &self.account else {
                    return;
                };
                token_id = Some(account.tokens[index].id.clone());
                settings.port(cx).map(|port| {
                    (
                        port,
                        Scan::Token {
                            account: account.clone(),
                            index,
                        },
                    )
                })
            }
        };
        let (port, scan) = match request {
            Ok(request) => request,
            Err(message) => {
                self.error = Some(message.into());
                cx.notify();
                return;
            }
        };
        self.focus.focus(window, cx);
        self.configuring = None;
        self.error = None;
        self.saving = true;
        let cancel = Arc::new(AtomicBool::new(false));
        self.cancel = Some(cancel.clone());
        let (backend, file, family) = (backend.clone(), file.clone(), self.family);
        let reply = cx.background_spawn(async move {
            backend.sync(&file, &p, &port, scan, &cancel)?;
            backend.account(&file, &p, family)
        });
        self.load = Some(cx.spawn(async move |this, cx| {
            let result = reply.await;
            let _ = this.update(cx, |this, cx| {
                this.cancel = None;
                this.saving = false;
                let failure = result.as_ref().err().map(|err| match err {
                    Error::Write(text) if text == "Missing or invalid RPC response" => {
                        "Check the local node and port. The node did not return a valid reply."
                            .into()
                    }
                    _ => err.to_string(),
                });
                let settings = this.current_settings().unwrap();
                match (token_id, failure) {
                    (Some(id), Some(error)) => {
                        settings.token_failures.insert(id, error);
                    }
                    (Some(id), None) => {
                        settings.token_failures.remove(&id);
                    }
                    (None, error) => settings.failure = error,
                }
                if let Ok(account) = result {
                    this.account = Some(Ok(account));
                }
                cx.notify();
            });
        }));
        cx.notify();
    }
}

impl Settings {
    pub(super) fn new(
        p: &Profile,
        family: Family,
        anchor: &str,
        window: &mut Window,
        cx: &mut Context<Shell>,
    ) -> Self {
        let mut fields = Vec::new();
        let mut add = |id: &'static str, label: &'static str, default: &str| {
            let input = cx.new(|cx| InputState::new(window, cx).default_value(default.to_owned()));
            cx.subscribe_in(
                &input,
                window,
                move |this, state, event: &InputEvent, window, cx| {
                    if matches!(event, InputEvent::Change) {
                        if private(id, &state.read(cx).value()) {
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
            fields.push(Field { id, label, input });
        };
        let port = match family {
            Family::Bitcoin => match p.network.as_str() {
                "regtest" => "18443",
                "signet" => "38332",
                _ => "8332",
            },
            Family::Evm => "8545",
            Family::Solana => "8899",
            Family::Core => "8080",
        };
        add(
            "port",
            "Port · Use your trusted local node or proxy on 127.0.0.1.",
            port,
        );
        match family {
            Family::Bitcoin => {
                add(
                    "wallet",
                    "Core wallet · Use a loaded, dedicated watch-only descriptor wallet.",
                    "",
                );
                add(
                    "birthday",
                    "Birthday · Enter Unix seconds or 0 for full history.",
                    "0",
                );
                add(
                    "gap",
                    "Gap · Scan 1–1000 unused addresses after the last activity.",
                    "20",
                );
            }
            Family::Evm => {
                add(
                    "block",
                    "Trusted block · This is a public block hash. Never paste a private key here.",
                    anchor,
                );
                add(
                    "count",
                    "Block count · Replace history with the latest 1–10000 blocks.",
                    "100",
                );
            }
            Family::Solana => add(
                "limit",
                "Signature limit · Replace history with the latest 1–1000 signatures.",
                "100",
            ),
            Family::Core => add(
                "start",
                "Start time · Enter Unix milliseconds or 0 for the earliest transfers.",
                "0",
            ),
        }
        Self {
            fields,
            cookie: None,
            failure: None,
            token_failures: HashMap::new(),
            reserved: None,
        }
    }

    pub(super) fn port(&self, cx: &App) -> Result<String, &'static str> {
        let port = self.fields[0].input.read(cx).value().trim().to_owned();
        if !port.parse::<u16>().is_ok_and(|p| p > 0) {
            return Err("Enter a local port from 1 to 65535.");
        }
        Ok(port)
    }

    pub(super) fn cookie_path(&self) -> Result<PathBuf, &'static str> {
        self.cookie
            .clone()
            .ok_or("Choose the Bitcoin Core cookie file.")
    }

    pub(super) fn port_field(&self) -> impl IntoElement + use<> {
        let f = &self.fields[0];
        form::field(f.id, f.label, &f.input)
    }

    pub(super) fn cookie_field(&self, cx: &mut Context<Shell>) -> impl IntoElement + use<> {
        div()
            .flex()
            .items_center()
            .gap_2()
            .child(
                Button::new("cookie")
                    .label("Choose cookie file")
                    .on_click(cx.listener(|this, _, _, cx| this.cookie(cx))),
            )
            .children(
                self.cookie
                    .as_ref()
                    .map(|path| div().flex_1().min_w_0().child(path.display().to_string())),
            )
    }

    pub(super) fn bitcoin_fields(&self, cx: &mut Context<Shell>) -> impl IntoElement + use<> {
        div()
            .flex()
            .flex_col()
            .gap_2()
            .children(
                self.fields
                    .iter()
                    .skip(1)
                    .map(|f| form::field(f.id, f.label, &f.input)),
            )
            .child(self.cookie_field(cx))
    }

    pub(super) fn request(&self, family: Family, cx: &App) -> Result<(String, Scan), &'static str> {
        if self
            .fields
            .iter()
            .any(|f| private(f.id, &f.input.read(cx).value()))
        {
            return Err(WARNING);
        }
        let get = |i: usize| self.fields[i].input.read(cx).value().trim().to_owned();
        let port = self.port(cx)?;
        let scan = match family {
            Family::Bitcoin => Scan::Bitcoin {
                cookie: self.cookie_path()?,
                wallet: get(1),
                birthday: get(2),
                gap: get(3),
            },
            Family::Evm => {
                let block = get(1);
                if !trusted_block(&block) {
                    return Err(
                        "Enter a public block hash with 0x followed by 64 hexadecimal digits.",
                    );
                }
                Scan::Evm {
                    block,
                    count: get(2),
                }
            }
            Family::Solana => Scan::Solana { limit: get(1) },
            Family::Core => Scan::Core { start: get(1) },
        };
        Ok((port, scan))
    }

    pub fn render(
        &self,
        p: &Profile,
        family: Family,
        token: Option<&Token>,
        cx: &mut Context<Shell>,
    ) -> gpui_kit::AnyElement {
        let network = network_name(p, family);
        let fields = div().flex().flex_col().gap_3();
        let fields = if let Some(t) = token {
            let detail = match &t.account {
                Some(source) => format!("Mint {}\nToken account {source}", t.contract),
                None => {
                    let note = if p.chain == "hype" {
                        "The node reads at or after the last synced block. Sync again if that block is old."
                    } else {
                        "This reads the latest block. If the account is older, sync it and refresh this token at the same block before you pay."
                    };
                    format!("Contract {}\n{note}", t.contract)
                }
            };
            fields
                .child(balances::label(
                    "refresh-detail",
                    format!("Refresh {} · {} · {network}\n{detail}", t.id, p.name),
                ))
                .child(self.port_field())
        } else {
            let mut fields=fields.child(div().text_lg().font_semibold().child(format!("Sync {} · {network}",p.name)))
            .child(match family {
                Family::Bitcoin=>"A scan can take two hours. Choose the cookie file from Bitcoin Core.",
                Family::Evm=>"Use a hash from an independent source. The first sync pins it. Token balances do not update.",
                Family::Solana=>"Only finalized activity is saved. Token balances do not update.",
                Family::Core=>"A later start or 2,000 transfers leaves history incomplete.",
            });
            for f in &self.fields {
                fields = fields.child(form::field(f.id, f.label, &f.input));
            }
            if family == Family::Bitcoin {
                fields = fields.child(self.cookie_field(cx));
            }
            fields
        };
        div()
            .size_full()
            .flex()
            .flex_col()
            .capture_action(cx.listener(Shell::paste_sync))
            .capture_key_down(|event, _, cx| {
                if event.is_held && matches!(event.keystroke.key.as_str(), "enter" | "space") {
                    cx.stop_propagation();
                }
            })
            .child(
                div()
                    .id("sync-fields")
                    .flex_1()
                    .min_h_0()
                    .overflow_y_scroll()
                    .p_4()
                    .child(fields),
            )
            .child(
                div()
                    .flex()
                    .justify_end()
                    .gap_2()
                    .p_4()
                    .child(
                        Button::new("start-sync")
                            .primary()
                            .label(if token.is_some() { "Refresh" } else { "Sync" })
                            .on_click(cx.listener(Shell::start)),
                    )
                    .child(Button::new("cancel").label("Cancel").on_click(cx.listener(
                        |this, _, window, cx| {
                            this.configuring = None;
                            this.error = None;
                            this.prompt = None;
                            this.focus.focus(window, cx);
                            cx.notify();
                        },
                    ))),
            )
            .into_any_element()
    }
}

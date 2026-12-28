use super::*;
use gpui_kit::component::input::{Paste, Textarea, TextareaState};

const ADDRESS_NETWORKS: &[(&str, &str)] = &[
    ("eth", "mainnet"),
    ("eth", "sepolia"),
    ("base", "mainnet"),
    ("base", "sepolia"),
    ("sol", "mainnet"),
    ("sol", "devnet"),
    ("hype", "mainnet"),
    ("hype", "testnet"),
];
const BITCOIN_NETWORKS: &[(&str, &str)] =
    &[("btc", "mainnet"), ("btc", "signet"), ("btc", "regtest")];
const EVM_PATH: &str = "m/44'/60'/0'/0/0";

pub(super) struct Form {
    chain: &'static str,
    network: &'static str,
    name: Entity<InputState>,
    address: Entity<InputState>,
    path: Entity<InputState>,
    receive: Entity<TextareaState>,
    change: Entity<TextareaState>,
    device: Entity<InputState>,
    port: Entity<InputState>,
    cookie: Option<PathBuf>,
}

impl Shell {
    pub(super) fn add(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        if self.saving
            || self.configuring.is_some()
            || self.receiving.is_some()
            || self.paying.is_some()
            || self.reviewing.is_some()
            || !matches!(self.state, State::Ready(_))
        {
            return;
        }
        let mut descriptor = || {
            let state = cx.new(|cx| {
                TextareaState::new(window, cx)
                    .soft_wrap(true)
                    .indent_with_tab(false)
                    .auto_grow(2, 40)
            });
            cx.subscribe_in(
                &state,
                window,
                |this, state, event: &InputEvent, window, cx| {
                    if matches!(event, InputEvent::Change) {
                        if secret(&state.read(cx).value()) {
                            state.update(cx, |s, cx| s.set_value("", window, cx));
                            this.warn(window, cx);
                        } else if this.error.as_deref() != Some(WARNING) {
                            this.error = None;
                        }
                        cx.notify();
                    }
                },
            )
            .detach();
            state
        };
        let (receive, change) = (descriptor(), descriptor());
        let mut input = |default: &'static str| {
            let state = cx.new(|cx| InputState::new(window, cx).default_value(default));
            cx.subscribe_in(
                &state,
                window,
                |this, state, event: &InputEvent, window, cx| {
                    if matches!(event, InputEvent::Change) {
                        if secret(&state.read(cx).value()) {
                            state.update(cx, |s, cx| s.set_value("", window, cx));
                            this.warn(window, cx);
                        } else if this.error.as_deref() != Some(WARNING) {
                            this.error = None;
                        }
                        cx.notify();
                    }
                },
            )
            .detach();
            state
        };
        let form = Form {
            chain: "eth",
            network: "mainnet",
            name: input(""),
            address: input(""),
            path: input(EVM_PATH),
            receive,
            change,
            device: input(""),
            port: input("8332"),
            cookie: None,
        };
        form.name.focus_handle(cx).focus(window, cx);
        self.form = Some(form);
        self.error = None;
        cx.notify();
    }

    pub(super) fn warn(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        self.focus.focus(window, cx);
        self.error = Some(WARNING.into());
        cx.notify();
    }

    fn paste(&mut self, _: &Paste, window: &mut Window, cx: &mut Context<Self>) {
        if cx
            .read_from_clipboard()
            .and_then(|item| item.text())
            .is_some_and(|s| secret(&s))
        {
            cx.stop_propagation();
            if let Some(f) = &self.form {
                for field in [&f.name, &f.address, &f.path, &f.port, &f.device] {
                    if field.focus_handle(cx).is_focused(window) {
                        field.update(cx, |s, cx| s.set_value("", window, cx));
                    }
                }
                for field in [&f.receive, &f.change] {
                    if field.focus_handle(cx).is_focused(window) {
                        field.update(cx, |s, cx| s.set_value("", window, cx));
                    }
                }
            }
            self.warn(window, cx);
        }
    }

    pub(super) fn cookie(&mut self, cx: &mut Context<Self>) {
        let paths = cx.prompt_for_paths(PathPromptOptions {
            files: true,
            directories: false,
            multiple: false,
            prompt: Some("Choose Bitcoin Core cookie".into()),
        });
        self.prompt = Some(cx.spawn(async move |this, cx| {
            if let Ok(Ok(Some(paths))) = paths.await
                && let Some(path) = paths.into_iter().next()
            {
                let _ = this.update(cx, |this, cx| {
                    let slot = if this.configuring.is_some()
                        || this.receiving.is_some()
                        || this.paying.is_some()
                        || this.reviewing.is_some()
                    {
                        this.current_settings().map(|s| &mut s.cookie)
                    } else {
                        this.form.as_mut().map(|f| &mut f.cookie)
                    };
                    if let Some(cookie) = slot {
                        if secret(&path.to_string_lossy()) {
                            *cookie = None;
                            this.error = Some(WARNING.into());
                        } else {
                            *cookie = Some(path);
                            this.error = None;
                        }
                        cx.notify();
                    }
                });
            }
        }));
    }

    fn save(&mut self, cx: &mut Context<Self>) {
        let Some(form) = &self.form else {
            return;
        };
        match form.request(cx) {
            Ok(request) => self.write(request, cx),
            Err(message) => {
                self.error = Some(message.into());
                cx.notify();
            }
        }
    }
}

fn fingerprints(descriptor: &str) -> String {
    descriptor
        .split('[')
        .skip(1)
        .filter_map(|key| key.split_once('/').map(|(fp, _)| fp))
        .filter(|fp| fp.len() == 8 && fp.bytes().all(|b| b.is_ascii_hexdigit()))
        .collect::<Vec<_>>()
        .join(", ")
}

impl Form {
    fn request(&self, cx: &App) -> Result<Write, &'static str> {
        let text = |input: &Entity<InputState>| input.read(cx).value().trim().to_string();
        let name = text(&self.name);
        let network = self.network.to_string();
        if name.is_empty() {
            return Err("Enter an account name.");
        }
        if self.chain != "btc" {
            let address = text(&self.address);
            if address.is_empty() {
                return Err("Enter a public address.");
            }
            return Ok(Write::Create {
                name,
                chain: self.chain.into(),
                network,
                address,
                path: text(&self.path),
            });
        }
        let receive = self.receive.read(cx).value().trim().to_string();
        let change = self.change.read(cx).value().trim().to_string();
        let fp = fingerprints(&receive);
        if fp.is_empty() || fp != fingerprints(&change) {
            return Err("Enter both descriptors with matching key fingerprints.");
        }
        let device = text(&self.device);
        let kind = if receive.starts_with("wsh(sortedmulti(") {
            if !device.is_empty() {
                return Err(
                    "Remove the device address for multisig. Compare the first address after import.",
                );
            }
            Import::Multisig
        } else if device.is_empty() {
            Import::Plain
        } else {
            Import::Hardware(device)
        };
        Ok(Write::Bitcoin {
            name,
            network,
            receive,
            change,
            kind,
            port: text(&self.port),
            cookie: self
                .cookie
                .clone()
                .ok_or("Choose the Bitcoin Core cookie file.")?,
        })
    }

    pub(super) fn render(&self, cx: &mut Context<Shell>) -> gpui_kit::AnyElement {
        let btc = self.chain == "btc";
        let modes = [
            ("address-mode", "Address", false),
            ("bitcoin", "Bitcoin descriptors", true),
        ]
        .map(|(id, label, is_btc)| {
            Button::new(id)
                .label(label)
                .when(is_btc == btc, |b| b.primary())
                .on_click(cx.listener(move |this, _, window, cx| {
                    if let Some(form) = &mut this.form
                        && (form.chain == "btc") != is_btc
                    {
                        (form.chain, form.network) = if is_btc {
                            BITCOIN_NETWORKS[0]
                        } else {
                            ADDRESS_NETWORKS[0]
                        };
                        if is_btc {
                            form.port
                                .update(cx, |s, cx| s.set_value("8332", window, cx));
                            form.cookie = None;
                        } else {
                            form.path
                                .update(cx, |s, cx| s.set_value(EVM_PATH, window, cx));
                        }
                        this.error = None;
                        cx.notify();
                    }
                }))
        });
        let mut networks = div().flex().flex_wrap().gap_1();
        for &(code, net) in if btc {
            BITCOIN_NETWORKS
        } else {
            ADDRESS_NETWORKS
        } {
            let label = format!("{} {net}", chain(code));
            networks = networks.child(
                Button::new(SharedString::from(format!("{code}-{net}")))
                    .small()
                    .label(label)
                    .when(self.chain == code && self.network == net, |b| b.primary())
                    .on_click(cx.listener(move |this, _, window, cx| {
                        if let Some(form) = &mut this.form {
                            if code == "btc" {
                                let port = match net {
                                    "regtest" => "18443",
                                    "signet" => "38332",
                                    _ => "8332",
                                };
                                form.port.update(cx, |s, cx| s.set_value(port, window, cx));
                            } else if code != form.chain {
                                form.path.update(cx, |s, cx| {
                                    s.set_value(
                                        if code == "sol" {
                                            "m/44'/501'/0'/0'"
                                        } else {
                                            EVM_PATH
                                        },
                                        window,
                                        cx,
                                    )
                                });
                            }
                            (form.chain, form.network) = (code, net);
                            this.error = None;
                            cx.notify();
                        }
                    })),
            );
        }
        let mut fields = div()
            .flex()
            .flex_col()
            .gap_2()
            .w_full()
            .child(
                div()
                    .flex()
                    .items_center()
                    .gap_3()
                    .child(div().text_xl().font_semibold().mr_3().child("Add account"))
                    .children(modes),
            )
            .child("Use public data only. Never enter a recovery phrase or private key.")
            .child(networks)
            .child(field("name", "Account name", &self.name));
        if btc {
            fields = fields
                .child(descriptor("receive", "Receive descriptor", &self.receive))
                .child(descriptor("change", "Change descriptor", &self.change))
                .child(
                    div()
                        .flex()
                        .gap_3()
                        .child(field(
                            "device",
                            "First address shown on the device (optional)",
                            &self.device,
                        ))
                        .child(div().w(px(120.)).child(field(
                            "port",
                            "Local node port",
                            &self.port,
                        ))),
                )
                .child(
                    div()
                        .flex()
                        .items_center()
                        .gap_3()
                        .child(
                            Button::new("cookie")
                                .label("Choose cookie file")
                                .on_click(cx.listener(|this, _, _, cx| this.cookie(cx))),
                        )
                        .child(
                            self.cookie
                                .as_ref()
                                .map(|p| p.display().to_string())
                                .unwrap_or_else(|| {
                                    "Choose the file from your local Bitcoin Core node.".into()
                                }),
                        ),
                );
        } else {
            fields = fields
                .child(field("address", "Public address", &self.address))
                .child(field("path", "Derivation path", &self.path))
                .child("Compare the address and path with your offline signer before saving.");
        }
        div().size_full().flex().flex_col().capture_action(cx.listener(Shell::paste)).child(div().id("fields").flex_1().min_h_0().overflow_y_scroll().px_6().py_3().child(fields))
            .child(div().flex().gap_2().justify_end().px_6().py_3().border_t_1().border_color(cx.theme().border)
                .when(btc,|s|{
                    let fp=fingerprints(&self.receive.read(cx).value());
                    s.child(div().id("fingerprints").role(Role::Label).aria_label(fp.clone()).test_support().flex_1().min_w_0().text_sm().child(if fp.is_empty(){"Compare key fingerprints with your offline signer or device before import.".into()}else{format!("Compare key fingerprints with your offline signer or device: {fp}")}))
                })
                .child(Button::new("save").primary().label(if btc{"Import account"}else{"Save account"}).on_click(cx.listener(|this,_,_,cx|this.save(cx))))
                .child(Button::new("cancel").label("Cancel").on_click(cx.listener(|this,_,window,cx|{this.form=None;this.error=None;this.focus.focus(window,cx);cx.notify();}))))
            .into_any_element()
    }
}

fn descriptor(
    id: &'static str,
    label: &'static str,
    state: &Entity<TextareaState>,
) -> impl IntoElement + use<> {
    div()
        .flex()
        .flex_col()
        .gap_1()
        .child(div().text_sm().font_medium().child(label))
        .child(
            div()
                .id(id)
                .role(Role::Group)
                .aria_label(label)
                .test_support()
                .child(Textarea::new(state).aria_label(label)),
        )
}

pub(super) fn field<I: Into<gpui_kit::ElementId>>(
    id: I,
    label: &'static str,
    state: &Entity<InputState>,
) -> impl IntoElement + use<I> {
    div()
        .flex()
        .flex_col()
        .flex_1()
        .min_w_0()
        .gap_1()
        .child(div().text_sm().font_medium().child(label))
        .child(Input::new(state).id(id).aria_label(label))
}

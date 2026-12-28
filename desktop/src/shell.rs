use std::{
    collections::HashMap,
    path::PathBuf,
    rc::Rc,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
};

use gpui_kit::{
    App, AppContext as _, ClickEvent, Context, FocusHandle, Focusable, IntoElement, KeyBinding,
    PathPromptOptions, Render, Role, ScrollHandle, SharedString, Task, TestSupportExt as _, Window,
    actions,
    component::{
        ActiveTheme as _, Disableable as _, IconName, Sizable as _, StyledExt,
        alert::Alert,
        button::{Button, ButtonVariants as _},
        spinner::Spinner,
        tag::Tag,
    },
    div,
    prelude::*,
    px, uniform_list,
};

use crate::backend::{Backend, Error, Import, Profile, WARNING, Write, secret};
use gpui_kit::{
    Entity,
    component::input::{Input, InputEvent, InputState},
};

use crate::backend::{Account, Entry, Family, Record, Scan, trusted_block};
#[cfg(test)]
thread_local! {pub static RENDERED:std::cell::Cell<usize>=const{std::cell::Cell::new(0)};}
mod balances;
mod pay;
mod receive;
mod review;
mod sync;
use sync::{Settings, Target};
mod form;
use form::Form;

actions!(sigmoid, [OpenWallet, Reload, Quit, AddAccount]);
pub const ADD_KEY: &str = if MAC { "cmd-n" } else { "ctrl-n" };

const MAC: bool = cfg!(target_os = "macos");
pub const OPEN_KEY: &str = if MAC { "cmd-o" } else { "ctrl-o" };
pub const RELOAD_KEY: &str = if MAC { "cmd-r" } else { "ctrl-r" };
pub const QUIT_KEY: &str = if MAC { "cmd-q" } else { "ctrl-q" };

pub fn bind_keys(cx: &mut App) {
    cx.bind_keys([
        KeyBinding::new(OPEN_KEY, OpenWallet, None),
        KeyBinding::new(ADD_KEY, AddAccount, None),
        KeyBinding::new(RELOAD_KEY, Reload, None),
        KeyBinding::new(QUIT_KEY, Quit, None),
    ]);
}

enum State {
    Closed,
    Loading,
    Ready(Rc<[Profile]>),
    Failed(Error),
}

pub struct Shell {
    backend: Result<Backend, Error>,
    file: Option<PathBuf>,
    state: State,
    chosen: usize,
    family: Family,
    account: Option<Result<Arc<Account>, Error>>,
    activity: bool,
    entry: Option<usize>,
    settings: HashMap<(String, Family), Settings>,
    configuring: Option<Target>,
    receiving: Option<receive::View>,
    paying: Option<pay::View>,
    reviewing: Option<review::View>,
    confirmation: ScrollHandle,
    cancel: Option<Arc<AtomicBool>>,
    snapshot_load: Option<Task<()>>,
    form: Option<Form>,
    error: Option<String>,
    saving: bool,
    focus: FocusHandle,
    // Dropping a task cancels it, so an old reply cannot replace a newer one.
    load: Option<Task<()>>,
    prompt: Option<Task<()>>,
}

impl Shell {
    pub fn new(
        backend: Result<Backend, Error>,
        file: Option<PathBuf>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Self {
        let focus = cx.focus_handle();
        focus.focus(window, cx);
        let mut shell = Self {
            backend,
            file,
            state: State::Closed,
            chosen: 0,
            family: Family::Bitcoin,
            account: None,
            activity: false,
            entry: None,
            settings: HashMap::new(),
            configuring: None,
            receiving: None,
            paying: None,
            reviewing: None,
            confirmation: ScrollHandle::new(),
            cancel: None,
            snapshot_load: None,
            form: None,
            error: None,
            saving: false,
            focus,
            load: None,
            prompt: None,
        };
        shell.reload(cx);
        shell
    }

    pub fn open(&mut self, file: PathBuf, cx: &mut Context<Self>) {
        if self.saving {
            return;
        }
        self.chosen = 0;
        self.settings.clear();
        self.state = State::Closed;
        self.file = Some(file);
        self.reload(cx);
    }

    fn reload(&mut self, cx: &mut Context<Self>) {
        if self.saving {
            return;
        }
        let name = match &self.state {
            State::Ready(profiles) => profiles.get(self.chosen).map(|p| p.name.clone()),
            _ => None,
        };
        self.read(name, cx);
    }

    fn read(&mut self, name: Option<String>, cx: &mut Context<Self>) {
        self.error = None;
        self.form = None;
        self.load = None;
        self.snapshot_load = None;
        self.receiving = None;
        self.paying = None;
        self.reviewing = None;
        self.prompt = None;
        self.account = None;
        self.configuring = None;
        self.state = match (&self.backend, &self.file) {
            (Err(e), _) => State::Failed(e.clone()),
            (Ok(_), None) => State::Closed,
            (Ok(backend), Some(file)) => {
                let (backend, file) = (backend.clone(), file.clone());
                let reply = cx.background_spawn(async move { backend.profiles(&file) });
                self.load = Some(cx.spawn(async move |this, cx| {
                    let reply = reply.await;
                    let _ = this.update(cx, |this, cx| {
                        this.state = match reply {
                            Ok(profiles) => {
                                if let Some(name) = name {
                                    if let Some(index) =
                                        profiles.iter().position(|p| p.name == name)
                                    {
                                        this.chosen = index;
                                    } else {
                                        this.error = Some(
                                            "The updated account was not found. Reload the wallet."
                                                .into(),
                                        );
                                    }
                                }
                                this.chosen = this.chosen.min(profiles.len().saturating_sub(1));
                                if let Some(p) = profiles.get(this.chosen) {
                                    this.family = p.family();
                                    this.load_account(p, cx);
                                }
                                State::Ready(profiles.into())
                            }
                            Err(e) => State::Failed(e),
                        };
                        cx.notify();
                    });
                }));
                State::Loading
            }
        };
        cx.notify();
    }

    fn write(&mut self, request: Write, cx: &mut Context<Self>) {
        let (Ok(backend), Some(file)) = (&self.backend, &self.file) else {
            return;
        };
        if self.saving {
            return;
        }
        self.saving = true;
        let (backend, file) = (backend.clone(), file.clone());
        let reply = cx.background_spawn(async move { backend.write(&file, request) });
        self.load = Some(cx.spawn(async move |this, cx| {
            let result = reply.await;
            let _ = this.update(cx, |this, cx| {
                this.saving = false;
                match result {
                    Ok(name) => this.read(Some(name), cx),
                    Err(e) => {
                        this.error = Some(e.to_string());
                        cx.notify();
                    }
                }
            });
        }));
        cx.notify();
    }

    fn choose(&mut self, cx: &mut Context<Self>) {
        if self.saving {
            return;
        }
        let paths = cx.prompt_for_paths(PathPromptOptions {
            files: true,
            directories: false,
            multiple: false,
            prompt: Some("Open wallet".into()),
        });
        self.prompt = Some(cx.spawn(async move |this, cx| {
            if let Ok(Ok(Some(paths))) = paths.await
                && let Some(path) = paths.into_iter().next()
            {
                let _ = this.update(cx, |this, cx| this.open(path, cx));
            }
        }));
    }

    fn header(&self, cx: &mut Context<Self>) -> impl IntoElement {
        let file = self.file.as_ref().map(|path| {
            let name = path.file_name().unwrap_or(path.as_os_str());
            div()
                .id("file")
                .role(Role::Label)
                .aria_label(format!("Open file {}", path.display()))
                .test_support()
                .truncate()
                .child(name.to_string_lossy().into_owned())
        });
        div()
            .flex()
            .items_center()
            .gap_3()
            .px_4()
            .py_3()
            .border_b_1()
            .border_color(cx.theme().border)
            .child(div().text_lg().font_semibold().child("Sigmoid"))
            .child(
                div()
                    .id("watch-only")
                    .role(Role::Status)
                    .aria_label("Watch-only. This app holds no keys.")
                    .test_support()
                    .child(Tag::secondary().small().child("Watch-only")),
            )
            .child(
                div()
                    .flex_1()
                    .min_w_0()
                    .text_sm()
                    .text_color(cx.theme().muted_foreground)
                    .children(file),
            )
            .child(
                Button::new("reload")
                    .small()
                    .ghost()
                    .icon(IconName::RefreshCw)
                    .label("Reload")
                    .disabled(self.file.is_none() || self.saving)
                    .loading(matches!(self.state, State::Loading))
                    .on_click(cx.listener(|this, _: &ClickEvent, _, cx| this.reload(cx))),
            )
            .child(
                Button::new("open")
                    .small()
                    .icon(IconName::FolderOpen)
                    .label("Open wallet")
                    .disabled(self.saving)
                    .on_click(cx.listener(|this, _: &ClickEvent, _, cx| this.choose(cx))),
            )
    }

    fn body(&self, cx: &mut Context<Self>) -> gpui_kit::AnyElement {
        if self.saving && self.cancel.is_none() {
            return message(
                "saving",
                if self.paying.is_some() || self.reviewing.is_some() {
                    "Updating payment"
                } else {
                    "Saving account"
                },
                "Wait for the wallet to finish.",
                cx,
            )
            .into_any_element();
        }
        if let Some(form) = &self.form {
            return form.render(cx);
        }
        match &self.state {
            State::Closed => message(
                "closed",
                "No wallet open",
                "Open a public wallet file made by sigmoid-wallet. Never open a recovery phrase or key file.",
                cx,
            )
            .into_any_element(),
            State::Loading => div()
                .id("loading")
                .role(Role::Status)
                .aria_label("Reading wallet")
                .test_support()
                .size_full()
                .flex()
                .items_center()
                .justify_center()
                .child(Spinner::new())
                .into_any_element(),
            State::Failed(error) => {
                let text = SharedString::from(error.to_string());
                div()
                    .id("failed")
                    .role(Role::Alert)
                    .aria_label(format!("{}. {text}", error.title()))
                    .test_support()
                    .p_4()
                    .child(Alert::error("error", text).title(error.title()))
                    .into_any_element()
            }
            State::Ready(profiles)=>{
                let rows=profiles.clone();
                let chosen=self.chosen;
                let shell=cx.entity().downgrade();
                let sidebar=div().flex().flex_col().w(px(236.)).flex_shrink_0().h_full().border_r_1().border_color(cx.theme().border)
                    .child(div().p_3().child(Button::new("add").disabled(self.saving || self.receiving.is_some() || self.paying.is_some() || self.reviewing.is_some()).primary().w_full().label("Add account").on_click(cx.listener(|this,_,window,cx|this.add(window,cx)))))
                    .child(uniform_list("profiles",rows.len(),move |range,_,cx|{
                        range.map(|i|{
                            let shell=shell.clone();
                            row(i,&rows[i],i==chosen,cx).test_support().on_click(move|_,_,cx|{
                                let _=shell.update(cx,|this,cx|this.choose_account(i,cx));
                            })
                        }).collect::<Vec<_>>()
                    }).flex_1().min_h_0());
                let detail=match profiles.get(chosen){
                    None=>message("empty","No accounts yet","Choose Add account to watch a public address or import Bitcoin descriptors.",cx).into_any_element(),
                    Some(p)=>self.detail(p,cx),
                };
                div().size_full().flex().child(sidebar).child(div().flex_1().min_w_0().h_full().child(detail)).into_any_element()
            }
        }
    }
}

fn message(
    id: &'static str,
    title: &'static str,
    text: &'static str,
    cx: &App,
) -> impl IntoElement {
    div()
        .id(id)
        .role(Role::Status)
        .aria_label(format!("{title}. {text}"))
        .test_support()
        .size_full()
        .flex()
        .flex_col()
        .items_center()
        .justify_center()
        .gap_2()
        .p_4()
        .child(div().text_lg().child(title))
        .child(
            div()
                .max_w(px(420.))
                .text_center()
                .text_sm()
                .text_color(cx.theme().muted_foreground)
                .child(text),
        )
}

fn chain(code: &str) -> &str {
    match code {
        "btc" => "Bitcoin",
        "eth" => "Ethereum",
        "base" => "Base",
        "sol" => "Solana",
        "hype" => "Hyperliquid",
        other => other,
    }
}

fn network_name(p: &Profile, family: Family) -> String {
    let chain = match family {
        Family::Core => "HyperCore",
        Family::Evm if p.chain == "hype" => "HyperEVM",
        _ => chain(&p.chain),
    };
    format!("{chain} {}", p.network)
}

fn value(label: &'static str, text: &str, cx: &App) -> impl IntoElement + use<> {
    div()
        .flex()
        .flex_col()
        .gap_1()
        .child(
            div()
                .text_sm()
                .text_color(cx.theme().muted_foreground)
                .child(label),
        )
        .child(
            div()
                .font_family(cx.theme().mono_font_family.clone())
                .child(text.to_string()),
        )
}

fn row(
    index: usize,
    profile: &Profile,
    chosen: bool,
    cx: &App,
) -> gpui_kit::Stateful<gpui_kit::Div> {
    let network = format!("{} {}", chain(&profile.chain), profile.network);
    div()
        .id(("profile", index))
        .role(Role::ListItem)
        .aria_label(format!("{}, {network}, {}", profile.name, profile.address))
        .h(px(72.))
        .w_full()
        .px_4()
        .flex()
        .flex_col()
        .justify_center()
        .gap_1()
        .cursor_pointer()
        .hover(|s| s.bg(cx.theme().muted))
        .when(chosen, |s| {
            s.bg(cx.theme().accent)
                .border_l_2()
                .border_color(cx.theme().primary)
        })
        .child(div().truncate().font_medium().child(profile.name.clone()))
        .child(div().text_sm().child(network))
}

impl Focusable for Shell {
    fn focus_handle(&self, _: &App) -> FocusHandle {
        self.focus.clone()
    }
}

impl Render for Shell {
    fn render(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        div()
            .track_focus(&self.focus)
            .on_action(cx.listener(|this, _: &OpenWallet, _, cx| this.choose(cx)))
            .on_action(cx.listener(|this, _: &Reload, _, cx| this.reload(cx)))
            .on_action(cx.listener(|this, _: &AddAccount, window, cx| this.add(window, cx)))
            .size_full()
            .flex()
            .flex_col()
            .bg(cx.theme().background)
            .text_color(cx.theme().foreground)
            .child(self.header(cx))
            .child(div().flex_1().min_h_0().child(self.body(cx)))
            .when_some(self.error.clone().filter(|_| !self.saving), |s, text| {
                s.child(
                    div()
                        .id("warning")
                        .role(Role::Alert)
                        .aria_label(text.clone())
                        .test_support()
                        .px_6()
                        .py_3()
                        .border_t_2()
                        .border_color(cx.theme().danger)
                        .font_medium()
                        .child(text),
                )
            })
    }
}

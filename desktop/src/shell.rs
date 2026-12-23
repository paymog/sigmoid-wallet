use std::{path::PathBuf, rc::Rc};

use gpui_kit::{
    App, AppContext as _, ClickEvent, Context, FocusHandle, Focusable, IntoElement, KeyBinding,
    PathPromptOptions, Render, Role, SharedString, Task, TestSupportExt as _, Window, actions,
    component::{
        ActiveTheme as _, Disableable as _, IconName, Sizable as _, StyledExt as _,
        alert::Alert,
        button::{Button, ButtonVariants as _},
        spinner::Spinner,
        tag::Tag,
    },
    div,
    prelude::*,
    px, uniform_list,
};

use crate::backend::{Backend, Error, Profile};

actions!(sigmoid, [OpenWallet, Reload, Quit]);

const MAC: bool = cfg!(target_os = "macos");
pub const OPEN_KEY: &str = if MAC { "cmd-o" } else { "ctrl-o" };
pub const RELOAD_KEY: &str = if MAC { "cmd-r" } else { "ctrl-r" };
pub const QUIT_KEY: &str = if MAC { "cmd-q" } else { "ctrl-q" };

pub fn bind_keys(cx: &mut App) {
    cx.bind_keys([
        KeyBinding::new(OPEN_KEY, OpenWallet, None),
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
            focus,
            load: None,
            prompt: None,
        };
        shell.reload(cx);
        shell
    }

    pub fn open(&mut self, file: PathBuf, cx: &mut Context<Self>) {
        self.file = Some(file);
        self.reload(cx);
    }

    fn reload(&mut self, cx: &mut Context<Self>) {
        self.load = None;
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
                            Ok(profiles) => State::Ready(profiles.into()),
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

    fn choose(&mut self, cx: &mut Context<Self>) {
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
                    .disabled(self.file.is_none())
                    .loading(matches!(self.state, State::Loading))
                    .on_click(cx.listener(|this, _: &ClickEvent, _, cx| this.reload(cx))),
            )
            .child(
                Button::new("open")
                    .small()
                    .icon(IconName::FolderOpen)
                    .label("Open wallet")
                    .on_click(cx.listener(|this, _: &ClickEvent, _, cx| this.choose(cx))),
            )
    }

    fn body(&self, cx: &mut Context<Self>) -> gpui_kit::AnyElement {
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
            State::Ready(profiles) if profiles.is_empty() => message(
                "empty",
                "No accounts yet",
                "This wallet file has no public accounts.",
                cx,
            )
            .into_any_element(),
            State::Ready(profiles) => {
                let rows = profiles.clone();
                uniform_list("profiles", rows.len(), move |range, _, cx| {
                    range.map(|i| row(i, &rows[i], cx)).collect::<Vec<_>>()
                })
                .size_full()
                .into_any_element()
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
        "sol" => "Solana",
        "hype" => "Hyperliquid",
        other => other,
    }
}

fn row(index: usize, profile: &Profile, cx: &App) -> impl IntoElement + use<> {
    let network = format!("{} {}", chain(&profile.chain), profile.network);
    let tag = if profile.network == "mainnet" {
        Tag::secondary()
    } else {
        Tag::warning().outline()
    };
    div()
        .id(("profile", index))
        .role(Role::ListItem)
        .aria_label(format!("{}, {network}, {}", profile.name, profile.address))
        .test_support()
        .h(px(64.))
        .w_full()
        .flex()
        .items_center()
        .justify_between()
        .gap_4()
        .px_4()
        .border_b_1()
        .border_color(cx.theme().border)
        .child(
            div()
                .flex()
                .flex_col()
                .gap_1()
                .child(div().font_medium().child(profile.name.clone()))
                .child(
                    div()
                        .text_sm()
                        .font_family(cx.theme().mono_font_family.clone())
                        .text_color(cx.theme().muted_foreground)
                        .child(profile.address.clone()),
                ),
        )
        .child(tag.small().child(network))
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
            .size_full()
            .flex()
            .flex_col()
            .bg(cx.theme().background)
            .text_color(cx.theme().foreground)
            .child(self.header(cx))
            .child(div().flex_1().min_h_0().child(self.body(cx)))
    }
}

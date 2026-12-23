mod backend;
mod shell;
#[cfg(test)]
mod tests;

use std::path::PathBuf;

use gpui_kit::{
    AppContext as _, Menu, MenuItem, TaskExt as _, TitlebarOptions, WindowBounds, WindowOptions,
    px, size,
};

use crate::{
    backend::Backend,
    shell::{AddAccount, OpenWallet, Quit, Reload, Shell},
};

const USAGE: &str = "Usage: sigmoid-desktop [--db FILE]";

fn arguments(mut args: impl Iterator<Item = std::ffi::OsString>) -> Result<Option<PathBuf>, ()> {
    match (args.next(), args.next(), args.next()) {
        (None, ..) => Ok(None),
        (Some(flag), Some(file), None) if flag == "--db" => Ok(Some(file.into())),
        _ => Err(()),
    }
}

fn main() {
    let Ok(file) = arguments(std::env::args_os().skip(1)) else {
        eprintln!("{USAGE}");
        std::process::exit(2);
    };
    gpui_kit::application()
        .with_assets(gpui_kit::assets::Assets)
        .run(move |cx| {
            gpui_kit::init(cx);
            shell::bind_keys(cx);
            cx.on_action(|_: &Quit, cx| cx.quit());
            cx.on_window_closed(|cx, _| {
                if cx.windows().is_empty() {
                    cx.quit();
                }
            })
            .detach();
            cx.set_menus([
                Menu::new("Sigmoid").items([MenuItem::action("Quit Sigmoid", Quit)]),
                Menu::new("File").items([
                    MenuItem::action("Open Wallet…", OpenWallet),
                    MenuItem::action("Add Account…", AddAccount),
                    MenuItem::action("Reload", Reload),
                ]),
            ]);
            let options = WindowOptions {
                window_bounds: Some(WindowBounds::centered(None, size(px(960.), px(640.)), cx)),
                window_min_size: Some(size(px(720.), px(420.))),
                titlebar: Some(TitlebarOptions {
                    title: Some("Sigmoid".into()),
                    ..Default::default()
                }),
                ..Default::default()
            };
            gpui_kit::open_window(options, cx, |window, cx| {
                cx.new(|cx| Shell::new(Backend::bundled(), file, window, cx))
            })
            .detach_and_log_err(cx);
            cx.activate(true);
        });
}

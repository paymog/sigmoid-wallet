//! Drives the shipped view in headless windows against the real reader.
//! Needs `sigmoid-wallet` and `sigmoid-view` in the repository root.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU32, Ordering},
};

use gpui_kit::{
    AppContext as _, Entity, Role, TestAppContext, Window, WindowHandle, base::Root, px, size,
    test::TestWindowExt as _,
};

use crate::{
    arguments,
    backend::{Backend, Error},
    shell::{self, Shell},
};

const ADDRESS: &str = "0x9858EfFD232B4033E47d90003D41EC34EcaEda94";

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap()
}

struct Wallet {
    dir: PathBuf,
}

impl Wallet {
    fn new() -> Self {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("sigmoid-shell-{}-{id}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let wallet = Self { dir };
        wallet.run(&["list"]);
        wallet
    }

    fn file(&self) -> PathBuf {
        self.dir.join("wallet.db")
    }

    fn run(&self, args: &[&str]) {
        let status = Command::new(root().join("sigmoid-wallet"))
            .arg("--db")
            .arg(self.file())
            .args(args)
            .stdout(std::process::Stdio::null())
            .status()
            .unwrap();
        assert!(status.success(), "{args:?}");
    }

    fn create(&self, name: &str, network: &str) {
        self.run(&[
            "create",
            name,
            "eth",
            "--network",
            network,
            ADDRESS,
            "--path",
            "m/44'/60'/0'/0/0",
        ]);
    }
}

impl Drop for Wallet {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn show(
    cx: &mut TestAppContext,
    backend: Result<Backend, Error>,
    file: Option<PathBuf>,
) -> (WindowHandle<Root>, Entity<Shell>) {
    cx.update(|cx| {
        gpui_kit::init(cx);
        shell::bind_keys(cx);
    });
    let mut view = None;
    let window = cx.open_window(size(px(960.), px(640.)), |window, cx| {
        let shell = cx.new(|cx| Shell::new(backend, file, window, cx));
        view = Some(shell.clone());
        Root::new(shell, window, cx)
    });
    (window, view.unwrap())
}

fn frame(
    cx: &mut TestAppContext,
    window: WindowHandle<Root>,
    check: impl FnOnce(&mut Window, &mut gpui_kit::App),
) {
    cx.run_until_parked();
    cx.update_window(window.into(), |_, window, cx| {
        window.render_frame(cx);
        check(window, cx);
    })
    .unwrap();
}

fn reader() -> Result<Backend, Error> {
    Backend::in_dir(root())
}

#[gpui_kit::test]
fn starts_without_a_wallet(cx: &mut TestAppContext) {
    let (window, _) = show(cx, reader(), None);
    frame(cx, window, |window, _| {
        assert!(
            window
                .find("closed")
                .label()
                .unwrap()
                .starts_with("No wallet open")
        );
        assert!(window.find("watch-only").visible());
        assert_eq!(window.find("reload").disabled(), Some(true));
    });
}

#[gpui_kit::test]
fn shows_accounts_with_their_network_and_reloads(cx: &mut TestAppContext) {
    let wallet = Wallet::new();
    let (window, _) = show(cx, reader(), Some(wallet.file()));
    frame(cx, window, |window, _| {
        assert!(
            window
                .find("empty")
                .label()
                .unwrap()
                .starts_with("No accounts yet")
        );
    });
    wallet.create("alpha", "mainnet");
    wallet.create("beta", "sepolia");
    let before = fs::read(wallet.file()).unwrap();
    frame(cx, window, |window, cx| window.click("reload", cx));
    frame(cx, window, |window, _| {
        let first = window.find(("profile", 0usize));
        assert_eq!(first.role(), Some(Role::ListItem));
        assert_eq!(
            first.label(),
            Some(format!("alpha, Ethereum mainnet, {ADDRESS}").as_str())
        );
        let second = window.find(("profile", 1usize));
        assert_eq!(
            second.label(),
            Some(format!("beta, Ethereum sepolia, {ADDRESS}").as_str())
        );
    });
    assert_eq!(fs::read(wallet.file()).unwrap(), before);

    // The keyboard does the same as the button.
    wallet.create("gamma", "sepolia");
    frame(cx, window, |window, cx| window.press(shell::RELOAD_KEY, cx));
    frame(cx, window, |window, _| {
        assert!(window.find(("profile", 2usize)).visible())
    });
}

#[gpui_kit::test]
fn replaces_accounts_with_the_refusal(cx: &mut TestAppContext) {
    let wallet = Wallet::new();
    wallet.create("alpha", "sepolia");
    let (window, shell) = show(cx, reader(), Some(wallet.file()));
    frame(cx, window, |window, _| {
        assert!(window.find(("profile", 0usize)).visible())
    });
    let bad = wallet.dir.join("bad.db");
    fs::write(&bad, "not a wallet").unwrap();
    cx.update(|cx| shell.update(cx, |shell, cx| shell.open(bad, cx)));
    frame(cx, window, |window, _| {
        let failed = window.find("failed");
        assert_eq!(failed.role(), Some(Role::Alert));
        assert_eq!(
            failed.label(),
            Some("Cannot read this wallet. file is not a database (storage)")
        );
        assert!(window.try_find(("profile", 0usize)).is_none());
    });
}

#[gpui_kit::test]
fn refuses_to_run_without_its_reader(cx: &mut TestAppContext) {
    let wallet = Wallet::new();
    let (window, _) = show(cx, Backend::in_dir(&wallet.dir), Some(wallet.file()));
    frame(cx, window, |window, _| {
        assert!(
            window
                .find("failed")
                .label()
                .unwrap()
                .starts_with("Wallet reader unavailable")
        );
    });
}

#[test]
fn accepts_only_a_wallet_file_argument() {
    let parse = |args: &[&str]| arguments(args.iter().map(Into::into));
    assert_eq!(parse(&[]), Ok(None));
    assert_eq!(parse(&["--db", "a"]), Ok(Some("a".into())));
    for args in [
        &["--db"][..],
        &["sign"],
        &["--db", "a", "sign"],
        &["--reader", "sigmoid"],
    ] {
        assert_eq!(parse(args), Err(()));
    }
}

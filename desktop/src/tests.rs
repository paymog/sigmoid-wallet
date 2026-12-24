//! Drives the shipped view in headless windows against the real reader.
//! Needs `sigmoid-wallet` and `sigmoid-view` in the repository root.

mod exchange;
mod payments;
mod review;
mod settlement;
mod tokens;

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU32, Ordering},
};

use gpui_kit::{
    AppContext as _, Entity, Role, TestAppContext, Window, WindowHandle,
    base::Root,
    px, size,
    test::{TestEventExt as _, TestWindowExt as _},
};

use crate::{
    arguments,
    backend::{Backend, Error, WARNING, secret},
    shell::{self, Shell},
};

const ADDRESS: &str = "0x9858EfFD232B4033E47d90003D41EC34EcaEda94";
const RECEIVE: &str = "wpkh([4ba43603/84'/1'/0']tpubDCXZhr2gyU3AsjyhdMmLs8MWsyMTcnjRB5A1UYshxLwaLe6nc9QxFTLUEent47xh2RvUDQekahUW1A3Xr2iTjEsSQqeG3q3JW5YiV9Mrg6z/0/*)#qpnnltzy";
const CHANGE: &str = "wpkh([4ba43603/84'/1'/0']tpubDCXZhr2gyU3AsjyhdMmLs8MWsyMTcnjRB5A1UYshxLwaLe6nc9QxFTLUEent47xh2RvUDQekahUW1A3Xr2iTjEsSQqeG3q3JW5YiV9Mrg6z/1/*)#34kjz7ju";
const FIRST: &str = "bcrt1q022amqf3jv7mg744rcjmst222dfazqvmurt943";
const PHRASE: &str =
    "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
const PASTE: &str = if cfg!(target_os = "macos") {
    "cmd-v"
} else {
    "ctrl-v"
};
const ALL: &str = if cfg!(target_os = "macos") {
    "cmd-a"
} else {
    "ctrl-a"
};

fn paste(window: &mut Window, cx: &mut gpui_kit::App, text: &str) {
    cx.write_to_clipboard(gpui_kit::ClipboardItem::new_string(text.into()));
    window.press(ALL, cx);
    window.press(PASTE, cx);
}

#[test]
fn refuses_private_material_only() {
    for s in [
        PHRASE,
        &PHRASE.replace(' ', "\n\t"),
        "xprv",
        "[12345678]tprvABC",
        "wpkh([12345678]Yprvabc)",
        "zprv",
        "Uprv",
        "vprv",
        &"f".repeat(64),
        &format!("0x{}", "A9".repeat(32)),
    ] {
        assert!(secret(s));
    }
    for prefix in ["5", "9", "L", "K", "c"] {
        let n = if prefix == "5" || prefix == "9" {
            50
        } else {
            51
        };
        assert!(secret(&format!("pk({prefix}{})", "a".repeat(n))));
    }
    let tpub = RECEIVE
        .split_once(']')
        .unwrap()
        .1
        .split('/')
        .next()
        .unwrap();
    for s in [
        ADDRESS,
        RECEIVE,
        CHANGE,
        FIRST,
        "m/44'/60'/0'/0/0",
        "/home/me/.bitcoin/regtest/.cookie",
        "xpub6C9wBcD1GC5ibwnrBAnFfD29YrFodQEMdSZi7zpZcSBgbMS5XvZs71fdzci6Xd1TEXPZbq8t3beTJyYvTAsDqoR9MEtxNJP4v7xJjD5KPRn",
        tpub,
        "HAgk14JpMQLgt6rVgv7cBQFJWFto5Dqxi472uT3DKpqk",
        // A public key can contain these letters by chance.
        "[4ba43603/84'/0'/0']xpub6C9wBcD1GC5ibwnrBAnFfDxprvodQEMdSZi7zpZcSBgbMS5XvZs71fdzci6Xd1",
    ] {
        assert!(!secret(s), "{s}");
    }
}

/// Linux refuses to run a file that a process forked by another test still holds open for writing.
pub fn install(from: &Path, to: &Path) {
    let status = Command::new("/bin/cp").arg("-p").args([from, to]).status();
    assert!(status.unwrap().success());
}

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
    show_height(cx, backend, file, 640.)
}

fn show_height(
    cx: &mut TestAppContext,
    backend: Result<Backend, Error>,
    file: Option<PathBuf>,
    height: f32,
) -> (WindowHandle<Root>, Entity<Shell>) {
    cx.update(|cx| {
        gpui_kit::init(cx);
        shell::bind_keys(cx);
    });
    let mut view = None;
    let window = cx.open_window(size(px(960.), px(height)), |window, cx| {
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

    // The keyboard does the same as the button, and the same account stays open.
    wallet.create("aardvark", "sepolia");
    frame(cx, window, |window, cx| window.press(shell::RELOAD_KEY, cx));
    frame(cx, window, |window, _| {
        assert!(window.find(("profile", 2usize)).visible());
        assert!(
            window
                .find("detail")
                .label()
                .unwrap()
                .starts_with("alpha, ")
        );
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

#[gpui_kit::test]
fn keyboard_create_and_select(cx: &mut TestAppContext) {
    let wallet = Wallet::new();
    wallet.create("a", "mainnet");
    let (handle, _) = show(cx, reader(), Some(wallet.file()));
    frame(cx, handle, |w, cx| {
        w.press(shell::ADD_KEY, cx);
        w.input("savings", cx);
        w.press("tab", cx);
        paste(w, cx, ADDRESS);
        w.press("tab", cx);
        paste(w, cx, "m/44'/60'/0'/0/2");
        w.press("tab", cx);
        w.press("enter", cx);
    });
    frame(cx, handle, |w, cx| {
        assert_eq!(
            w.find("detail").label(),
            Some(
                format!("savings, Ethereum mainnet, {ADDRESS}, m/44'/60'/0'/0/2, Not default")
                    .as_str()
            )
        );
        w.click("select", cx);
    });
    frame(cx, handle, |w, cx| {
        assert!(w.find("detail").label().unwrap().ends_with(", Default"));
        w.click(("profile", 0usize), cx);
        assert!(w.find("detail").label().unwrap().starts_with("a, "));
    });
    assert!(reader().unwrap().profiles(&wallet.file()).unwrap()[1].selected);
}

#[gpui_kit::test]
fn refuses_bad_address_path_and_duplicate(cx: &mut TestAppContext) {
    let wallet = Wallet::new();
    wallet.create("savings", "mainnet");
    let (handle, _) = show(cx, reader(), Some(wallet.file()));
    frame(cx, handle, |w, cx| {
        w.click("add", cx);
        w.input("savings", cx);
        w.click("sol-devnet", cx);
        w.click("address", cx);
        paste(w, cx, ADDRESS);
        w.click("save", cx);
    });
    frame(cx, handle, |w, cx| {
        assert_eq!(
            w.find("warning").label(),
            Some("Expected a public address on a supported network")
        );
        w.click("eth-sepolia", cx);
        w.click("path", cx);
        paste(w, cx, "wrong");
        w.click("save", cx);
    });
    frame(cx, handle, |w, cx| {
        assert_eq!(w.find("warning").label(), Some("Invalid derivation path"));
        w.click("path", cx);
        paste(w, cx, "m/44'/60'/0'/0/0");
        w.click("save", cx);
    });
    frame(cx, handle, |w, _| {
        assert!(
            w.find("warning")
                .label()
                .unwrap()
                .contains("already in use")
        )
    });
    assert_eq!(reader().unwrap().profiles(&wallet.file()).unwrap().len(), 1);
}

#[gpui_kit::test]
fn refuses_phrase_before_launch(cx: &mut TestAppContext) {
    use std::os::unix::fs::PermissionsExt;
    let wallet = Wallet::new();
    let marker = wallet.dir.join("started");
    let script = wallet.dir.join("source");
    fs::write(&script, format!("#!/bin/sh\n: > '{}'\n", marker.display())).unwrap();
    fs::set_permissions(&script, fs::Permissions::from_mode(0o700)).unwrap();
    install(&script, &wallet.dir.join("sigmoid-wallet"));
    install(
        &root().join("sigmoid-view"),
        &wallet.dir.join("sigmoid-view"),
    );
    let before = fs::read(wallet.file()).unwrap();
    let (handle, _) = show(cx, Backend::in_dir(&wallet.dir), Some(wallet.file()));
    frame(cx, handle, |w, cx| {
        w.click("add", cx);
        w.input("watch", cx);
        w.click("address", cx);
        paste(w, cx, PHRASE);
    });
    frame(cx, handle, |w, cx| {
        assert_eq!(w.find("warning").label(), Some(WARNING));
        w.click("save", cx);
    });
    frame(cx, handle, |w, _| {
        assert_eq!(w.find("warning").label(), Some("Enter a public address."))
    });
    assert!(!marker.exists());
    assert_eq!(fs::read(wallet.file()).unwrap(), before);
}

#[test]
fn phrase_absent_from_output() {
    let out = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "tests::refuses_phrase_before_launch",
            "--nocapture",
        ])
        .output()
        .unwrap();
    assert!(out.status.success() && String::from_utf8_lossy(&out.stdout).contains("1 passed"));
    for stream in [&out.stdout, &out.stderr] {
        assert!(!String::from_utf8_lossy(stream).contains(PHRASE));
    }
}

#[gpui_kit::test]
fn import_with_local_core(cx: &mut TestAppContext) {
    use std::net::TcpListener;
    let wallet = Wallet::new();
    let cookie = wallet.dir.join(".cookie");
    fs::write(&cookie, format!("__cookie__:{}", "0".repeat(64))).unwrap();
    let (handle, _) = show(cx, reader(), Some(wallet.file()));
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port().to_string();
    let closed = TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
        .port()
        .to_string();
    frame(cx, handle, |w, cx| {
        w.click("add", cx);
        w.input("vault", cx);
        w.click("bitcoin", cx);
        w.click("btc-regtest", cx);
        for (id, value) in [("receive", RECEIVE), ("change", CHANGE), ("port", &closed)] {
            w.click(id, cx);
            paste(w, cx, value);
        }
        w.click("cookie", cx);
    });
    cx.simulate_path_prompt_response(|_| Some(vec![cookie]));
    frame(cx, handle, |w, cx| {
        assert_eq!(w.find("fingerprints").label(), Some("4ba43603"));
        w.click("save", cx);
    });
    frame(cx, handle, |w, cx| {
        assert_eq!(
            w.find("warning").label(),
            Some("Cannot reach Bitcoin Core. Check that it is running, and check the port.")
        );
        w.click("port", cx);
        paste(w, cx, &port);
        w.click("device", cx);
        paste(w, cx, FIRST);
        w.click("save", cx);
    });
    let server = core(
        listener,
        &[FIRST, "bcrt1qlfr2dxd9n8wvgtt2t39atsvd4luxrk8v390ycj"],
    );
    frame(cx, handle, |w, _| {
        assert!(w.find("detail").label().unwrap().contains(FIRST))
    });
    server.join().unwrap();
}

fn cursor(wallet: &Wallet) -> String {
    let output = Command::new("python3").args(["-c",
        "import sqlite3,sys; db=sqlite3.connect(sys.argv[1]); print(db.execute('SELECT external, internal FROM cursors').fetchall() if db.execute(\"SELECT 1 FROM sqlite_master WHERE name='cursors'\").fetchone() else [])"])
        .arg(wallet.file()).output().unwrap();
    assert!(output.status.success());
    String::from_utf8(output.stdout).unwrap()
}

#[gpui_kit::test]
fn receive_reserves_only_on_request(cx: &mut TestAppContext) {
    use std::net::TcpListener;
    const NEXT: &str = "bcrt1qlfr2dxd9n8wvgtt2t39atsvd4luxrk8v390ycj";
    let wallet = Wallet::new();
    let cookie = wallet.dir.join(".cookie");
    fs::write(&cookie, format!("__cookie__:{}", "0".repeat(64))).unwrap();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port().to_string();
    let server = core(listener.try_clone().unwrap(), &[FIRST, NEXT]);
    wallet.run(&[
        "import-btc",
        "Bitcoin",
        "--network",
        "regtest",
        "--port",
        &port,
        "--cookie",
        cookie.to_str().unwrap(),
        RECEIVE,
        CHANGE,
    ]);
    server.join().unwrap();
    wallet.create("Ethereum", "sepolia");
    let initial = cursor(&wallet);
    let (window, shell) = show(cx, reader(), Some(wallet.file()));
    frame(cx, window, |w, cx| {
        w.click("sync", cx);
        w.click("port", cx);
        paste(w, cx, &port);
        w.click("cookie", cx);
    });
    cx.simulate_path_prompt_response(|_| Some(vec![cookie]));
    frame(cx, window, |w, cx| {
        w.click("cancel", cx);
        w.click("receive", cx);
        assert!(w.try_find("qr").is_none());
        assert!(w.try_find("destination").is_none());
        w.click("reload", cx);
    });
    frame(cx, window, |w, cx| w.click("receive", cx));
    assert_eq!(cursor(&wallet), initial);
    for (index, address) in [(1, FIRST), (2, NEXT)] {
        let server = core(
            listener.try_clone().unwrap(),
            if index == 1 { &[FIRST] } else { &[NEXT] },
        );
        frame(cx, window, |w, cx| {
            if index == 1 {
                w.click("port", cx);
                w.press("tab", cx);
                w.press("tab", cx);
                w.key_down("enter", true, cx);
                assert!(w.try_find("reserve").is_some());
                w.key_down("enter", false, cx);
                w.key_down("enter", true, cx);
                w.key_up("enter", cx);
            } else {
                w.click("new-address", cx);
                w.double_click("reserve", cx);
            }
        });
        frame(cx, window, |w, cx| {
            assert_eq!(w.find("destination").value(), Some(address));
            assert!(w.find("qr").label().unwrap().ends_with(address));
            let newest = format!("Index {}: {address}", index - 1);
            assert_eq!(w.find(("address", 0usize)).label(), Some(newest.as_str()));
            assert!(
                w.find("discovery")
                    .label()
                    .unwrap()
                    .contains("Sync this account first")
            );
            w.click("copy", cx);
            assert_eq!(
                cx.read_from_clipboard().unwrap().text().as_deref(),
                Some(address)
            );
            assert_eq!(w.find("copy").label(), Some("Address copied"));
            w.click(("profile", 1usize), cx);
            assert!(w.try_find("qr").is_none());
            w.click("receive", cx);
            assert_eq!(w.find("destination").value(), Some(ADDRESS));
            w.click(("profile", 0usize), cx);
            w.click("reload", cx);
        });
        server.join().unwrap();
        frame(cx, window, |w, cx| {
            w.click("receive", cx);
            assert_eq!(w.find("destination").value(), Some(address));
            w.render_frame(cx);
            w.render_frame(cx);
        });
        assert_eq!(cursor(&wallet), format!("[({index}, 0)]\n"));
    }
    drop(listener);
    frame(cx, window, |w, cx| {
        w.click("new-address", cx);
        w.click("reserve", cx);
    });
    frame(cx, window, |w, cx| {
        assert!(
            w.find("warning")
                .label()
                .unwrap()
                .contains("Could not reserve")
        );
        w.click("back", cx);
        w.click("receive", cx);
        assert!(w.try_find("destination").is_none());
        assert!(w.try_find("qr").is_none());
    });
    assert_eq!(cursor(&wallet), "[(2, 0)]\n");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port().to_string();
    let server = core(listener.try_clone().unwrap(), &[NEXT]);
    frame(cx, window, |w, cx| {
        w.click("port", cx);
        paste(w, cx, &port);
        w.click("reserve", cx);
    });
    frame(cx, window, |w, cx| {
        assert_eq!(w.find("destination").value(), Some(NEXT));
        shell.update(cx, |shell, cx| shell.open(wallet.file(), cx));
    });
    server.join().unwrap();
    frame(cx, window, |w, cx| {
        w.click("receive", cx);
        assert!(w.try_find("qr").is_none());
        w.click("port", cx);
        paste(w, cx, &port);
        w.click("cookie", cx);
    });
    cx.simulate_path_prompt_response(|_| Some(vec![wallet.dir.join(".cookie")]));
    let late = core(listener, &[FIRST]);
    frame(cx, window, |w, cx| {
        assert_eq!(
            w.find(("copy-address", 0usize)).label(),
            Some("Copy address 2")
        );
        assert!(
            w.find(("address", 2usize))
                .label()
                .unwrap()
                .ends_with(FIRST)
        );
        w.click(("copy-address", 2usize), cx);
        assert_eq!(
            cx.read_from_clipboard().unwrap().text().as_deref(),
            Some(FIRST)
        );
        w.click("reserve", cx);
    });
    // Stop between the real helper's commit and delivery to the view.
    while cursor(&wallet) == "[(3, 0)]\n" {
        assert!(cx.executor().tick());
    }
    assert_eq!(cursor(&wallet), "[(4, 0)]\n");
    late.join().unwrap();
    cx.update_window(window.into(), |_, w, cx| {
        w.click(("profile", 1usize), cx);
        w.click("receive", cx);
    })
    .unwrap();
    frame(cx, window, |w, cx| {
        assert_eq!(w.find("destination").value(), Some(ADDRESS));
        assert!(w.find("qr").label().unwrap().ends_with(ADDRESS));
        w.click(("profile", 0usize), cx);
        w.click("receive", cx);
        assert!(w.try_find("qr").is_none());
        assert!(w.find("reserve").visible());
    });
    frame(cx, window, |w, _| {
        assert_eq!(
            w.find(("copy-address", 0usize)).label(),
            Some("Copy address 3")
        );
    });
    assert_eq!(cursor(&wallet), "[(4, 0)]\n");
}

#[gpui_kit::test]
fn old_addresses_scroll_without_copying_guesses(cx: &mut TestAppContext) {
    let wallet = Wallet::snapshots(
        "CREATE TABLE descriptors(name,receive,change);
         INSERT INTO descriptors VALUES('Bitcoin','wsh(sortedmulti(...))','change');
         CREATE TABLE cursors(xpub,external,internal);
         INSERT INTO cursors SELECT address,100,0 FROM profiles WHERE name='Bitcoin';",
    );
    let (window, _) = show(cx, reader(), Some(wallet.file()));
    frame(cx, window, |w, cx| w.click("receive", cx));
    frame(cx, window, |w, cx| {
        assert_eq!(
            w.find(("address", 0usize)).label(),
            Some("Index 99: Address not saved. It may not have been reserved.")
        );
        assert!(w.try_find(("copy-address", 0usize)).is_none());
        assert!(w.find("reserve").visible());
        w.click("port", cx);
        w.press("pagedown", cx);
        w.press("pagedown", cx);
    });
    frame(cx, window, |w, _| assert!(!w.find("reserve").visible()));
    assert_eq!(cursor(&wallet), "[(100, 0)]\n");
}

#[gpui_kit::test]
fn receive_uses_the_active_network_and_side(cx: &mut TestAppContext) {
    let wallet = Wallet::snapshots("");
    let (window, _) = show(cx, reader(), Some(wallet.file()));
    for (i, side, network, address) in [
        (1usize, None, "Ethereum sepolia", ADDRESS),
        (2, None, "HyperCore testnet", ADDRESS),
        (2, Some("evm"), "HyperEVM testnet", ADDRESS),
        (
            4,
            None,
            "Solana devnet",
            "HAgk14JpMQLgt6rVgv7cBQFJWFto5Dqxi472uT3DKpqk",
        ),
    ] {
        frame(cx, window, |w, cx| {
            if let Some(side) = side {
                w.click("back", cx);
                w.click(side, cx);
            } else {
                w.click(("profile", i), cx);
            }
            assert!(w.try_find("qr").is_none());
            w.click("receive", cx);
            assert_eq!(w.find("network").label(), Some(network));
            assert_eq!(w.find("destination").value(), Some(address));
            assert!(w.find("qr").label().unwrap().ends_with(address));
            assert_eq!(w.find("copy").label(), Some("Copy address"));
            w.click("copy", cx);
            assert_eq!(
                cx.read_from_clipboard().unwrap().text().as_deref(),
                Some(address)
            );
        });
    }
}

fn core(
    listener: std::net::TcpListener,
    addresses: &'static [&'static str],
) -> std::thread::JoinHandle<()> {
    let handshake = [
        serde_json::json!({"chain":"regtest"}),
        serde_json::json!("0f9188f13cb7b2c71f2a335e3a4fc328bf5beb436012afca590b1a11466e2206"),
    ];
    replies(
        listener,
        handshake
            .into_iter()
            .chain(addresses.iter().map(|addr| serde_json::json!([addr]))),
    )
}

fn replies(
    listener: std::net::TcpListener,
    results: impl IntoIterator<Item = serde_json::Value> + Send + 'static,
) -> std::thread::JoinHandle<()> {
    use std::io::{Read, Write};
    std::thread::spawn(move || {
        for result in results {
            let (mut stream, _) = listener.accept().unwrap();
            let mut buf = [0; 4096];
            let mut n = 0;
            while !buf[..n].ends_with(b"}") {
                let read = stream.read(&mut buf[n..]).unwrap();
                assert!(read > 0);
                n += read;
            }
            let body =
                serde_json::json!({"jsonrpc":"2.0","id":"sigmoid","result":result}).to_string();
            write!(
                stream,
                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            )
            .unwrap();
        }
    })
}

#[gpui_kit::test]
fn multisig_import(cx: &mut TestAppContext) {
    const FIRST_MULTI: &str = "bcrt1q6pwz3zlj3gx57yxqufuvxg277ftw8qenplzh6cvt6kscsxk6vp9stxpna3";
    let wallet = Wallet::new();
    let cookie = wallet.dir.join(".cookie");
    fs::write(&cookie, format!("__cookie__:{}", "0".repeat(64))).unwrap();
    let (handle, _) = show(cx, reader(), Some(wallet.file()));
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port().to_string();
    let server = core(
        listener,
        &[
            FIRST_MULTI,
            "bcrt1qsrxz7k3sgx8lhpkvjzzp0ca9k9kvy5tzw7pj8g5mq4pe63gpjffsgs2md8",
            "bcrt1qu05t9zed0hfjjqlk63r52eueh79f5p5ynp2vnvgk8550c53hk8ysmsr93c",
            "bcrt1qxnhntwdlhuz0jym8hqxc9c28ektdz5c776ahrpw92pkgtz770c8sgqjyer",
            "bcrt1q3xqnma6g56kcemnejs4p3mre58je0j4sl0mmvppar6aunl8tfrmq5rvw5l",
            "bcrt1qzhc6e90ryv5epj2xe8tzqf04uly8wpk53ggnzk7sqlh8vxmzgm5qn8cerl",
            FIRST_MULTI,
        ],
    );
    let receive = "wsh(sortedmulti(2,[4ba43603/48'/1'/0'/2']tpubDDwf2gdFxFahr9RUtDQCuZmsx34CfdZ7RALAirwC2FGeLBzW1TDiEpqFeRdxLdZD7rfsbZHYwSaT6CLM3TAcYRw6xfRv4U6KCQt4Zuhvjkz/0/*,[8dfc9b34/48'/1'/0'/2']tpubDEXiq2SVhhqALktxfVFgj3C9M3T2G7xL11iezYg2LJAf245YkNyqp2K9TrvHABDCp2232k34UegU4aKEtUZNigit8EEqoLNe2JKMzMiLwYq/0/*))#a7npf62p";
    let change = receive
        .replace("/0/*", "/1/*")
        .replace("a7npf62p", "ydq98fl5");
    frame(cx, handle, |w, cx| {
        w.click("add", cx);
        w.input("multisig", cx);
        w.click("bitcoin", cx);
        w.click("btc-regtest", cx);
        w.click("port", cx);
        paste(w, cx, &port);
        w.click("cookie", cx);
    });
    cx.simulate_path_prompt_response(|_| Some(vec![cookie]));
    frame(cx, handle, |w, cx| {
        for (id, value) in [("receive", receive), ("change", &change)] {
            w.click(id, cx);
            paste(w, cx, value);
        }
    });
    frame(cx, handle, |w, cx| {
        assert_eq!(w.find("fingerprints").label(), Some("4ba43603, 8dfc9b34"));
        w.click("save", cx);
    });
    frame(cx, handle, |w, _| {
        assert!(w.find("detail").label().unwrap().contains(FIRST_MULTI))
    });
    server.join().unwrap();
}

impl Wallet {
    fn snapshots(extra: &str) -> Self {
        use std::io::Write;
        let wallet = Wallet::new();
        let mut sql = Command::new("python3")
            .args([
                "-c",
                "import sqlite3, sys; sqlite3.connect(sys.argv[1]).executescript(sys.stdin.read())",
            ])
            .arg(wallet.file())
            .stdin(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = sql.stdin.take().unwrap();
        input.write_all(include_bytes!("snapshots.sql")).unwrap();
        input.write_all(extra.as_bytes()).unwrap();
        drop(input);
        assert!(sql.wait().unwrap().success());
        wallet
    }

    fn result(&self, command: &str, name: &str) -> serde_json::Value {
        let output = Command::new(root().join("sigmoid-view"))
            .arg("--db")
            .arg(self.file())
            .args([command, name])
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let mut doc: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        doc["result"].take()
    }
}

#[gpui_kit::test]
fn displays_saved_base_units_and_activity(cx: &mut TestAppContext) {
    let wallet = Wallet::snapshots("");
    let (window, _) = show(cx, reader(), Some(wallet.file()));
    for (index, name, command, field, main) in [
        (0usize, "Bitcoin", "balance", "spendable", "1.23456789 BTC"),
        (
            1,
            "Ethereum",
            "evm-show",
            "balance",
            "18.446744073709551617 ETH",
        ),
        (2, "Hyperliquid", "hyper-show", "available", "2.3 HYPE"),
        (4, "Solana", "sol-show", "balance", "1.03 SOL"),
    ] {
        let saved = wallet.result(command, name);
        frame(cx, window, |w, cx| w.click(("profile", index), cx));
        frame(cx, window, |w, cx| {
            let balance = w.find("balance");
            let amount = balance.label().unwrap();
            assert!(
                amount.contains(main) && amount.contains(saved[field].as_str().unwrap()),
                "{amount}"
            );
            let coverage = w.find("coverage");
            let text = coverage.label().unwrap();
            assert!(text.contains(if index == 1 {
                "Last checked · 2024-12-31 23:59:59 UTC"
            } else {
                "Refresh time unknown"
            }));
            let point = &saved["observation"];
            assert!(
                text.contains(
                    point["hash"]
                        .as_str()
                        .or(point["blockhash"].as_str())
                        .unwrap_or("No observation is stored")
                )
            );
            assert!(text.contains(saved["reason"].as_str().unwrap_or("History complete")));
            if index == 2 {
                assert!(
                    w.find("escrow")
                        .label()
                        .unwrap()
                        .contains("0.00006 HYPE  ·  6000")
                );
                assert!(!amount.contains("6000"));
            }
            if index == 1 || index == 4 {
                let list = wallet.result("tokens", name);
                for (i, token) in list["tokens"].as_array().unwrap().iter().enumerate() {
                    let row = w.find(("token", i));
                    let label = row.label().unwrap();
                    assert!(
                        label.contains("coin") && label.contains(token["asset"].as_str().unwrap())
                    );
                    assert!(label.contains(token["balance"].as_str().unwrap()));
                    assert!(label.contains(if index == 4 {
                        "Last checked · 2025-03-01 00:00:00 UTC"
                    } else {
                        "Refresh time unknown"
                    }));
                    assert!(label.contains(if index == 4 {
                        "1.234567 tokens"
                    } else if token["decimals"].is_null() {
                        "Decimals unknown"
                    } else {
                        "18.446744073709551617 tokens"
                    }));
                }
            }
            w.click("activity", cx);
        });
        frame(cx, window, |w, cx| {
            let first = w.find(("entry", 0usize));
            let text = first.label().unwrap();
            if index == 0 {
                let rows = wallet.result("history", name);
                assert!(text.contains(rows["outputs"][0]["txid"].as_str().unwrap()));
                assert!(
                    w.find(("entry", 1usize))
                        .label()
                        .unwrap()
                        .contains("pending  ·  0.00000099 BTC")
                );
                let conflict = w.find(("entry", 2usize));
                assert!(
                    conflict
                        .label()
                        .unwrap()
                        .contains(rows["unsettled"][0]["rival"].as_str().unwrap())
                );
            } else {
                let key = match index {
                    1 => "txid",
                    2 => "hash",
                    _ => "signature",
                };
                assert!(text.contains(saved["history"][0][key].as_str().unwrap()));
            }
            let detail = text.to_owned();
            w.click(("entry", 0usize), cx);
            assert_eq!(w.find("transaction").label(), Some(detail.as_str()));
        });
    }
    frame(cx, window, |w, cx| w.click(("profile", 3usize), cx));
    frame(cx, window, |w, cx| {
        assert!(
            w.find("no-snapshot")
                .label()
                .unwrap()
                .contains("No snapshot yet")
        );
        assert!(w.try_find("balance").is_none());
        w.click(("profile", 2usize), cx);
    });
    frame(cx, window, |w, cx| w.click("evm", cx));
    frame(cx, window, |w, _| {
        assert!(
            w.find("balance")
                .label()
                .unwrap()
                .contains("0 HYPE  ·  0 wei")
        );
        assert!(w.find("no-activity").visible());
    });
}

#[gpui_kit::test]
fn sync_reads_the_new_snapshot_from_loopback(cx: &mut TestAppContext) {
    use serde_json::json;
    let wallet = Wallet::snapshots("");
    assert!(wallet.result("sol-show", "Solana")["refreshed_at"].is_null());
    let (window, _) = show(cx, reader(), Some(wallet.file()));
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port().to_string();
    let server = replies(
        listener,
        [
            json!("EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"),
            json!({"value":{"blockhash":"11111111111111111111111111111111","lastValidBlockHeight":505}}),
            json!({"context":{"slot":503},"value":123456789}),
            json!(1),
            json!([]),
        ],
    );
    frame(cx, window, |w, cx| w.click(("profile", 4usize), cx));
    frame(cx, window, |w, cx| {
        w.click("sync", cx);
        paste(w, cx, &port);
        w.click("start-sync", cx);
        assert_eq!(w.find("reload").disabled(), Some(true));
        assert!(w.find("stop").visible());
        w.press(shell::ADD_KEY, cx);
        assert!(w.try_find("save").is_none());
    });
    let mut saved = String::new();
    frame(cx, window, |w, _| {
        assert!(
            w.find("balance")
                .label()
                .unwrap()
                .contains("0.123456789 SOL  ·  123456789 lamports")
        );
        saved = w.find("coverage").label().unwrap().to_owned();
        assert!(saved.contains("History incomplete"));
        assert!(saved.contains("Last checked · "));
    });
    server.join().unwrap();
    assert!(wallet.result("sol-show", "Solana")["refreshed_at"].is_string());
    assert_eq!(wallet.result("sol-show", "Solana")["slot"], "503");
    let (reopened, _) = show(cx, reader(), Some(wallet.file()));
    frame(cx, reopened, |w, cx| w.click(("profile", 4usize), cx));
    frame(cx, reopened, |w, _| {
        assert_eq!(w.find("coverage").label(), Some(saved.as_str()));
    });
}

#[gpui_kit::test]
fn only_the_trusted_block_field_allows_hashes(cx: &mut TestAppContext) {
    let wallet = Wallet::snapshots("");
    let (window, _) = show(cx, reader(), Some(wallet.file()));
    let hash = format!("0x{}", "aB".repeat(32));
    for (index, ids) in [
        (0usize, &["port", "wallet", "birthday", "gap"][..]),
        (1, &["port", "count"]),
        (2, &["port", "start"]),
        (4, &["port", "limit"]),
    ] {
        frame(cx, window, |w, cx| w.click(("profile", index), cx));
        frame(cx, window, |w, cx| {
            w.click("sync", cx);
            if index == 1 {
                w.click("block", cx);
                paste(w, cx, &hash);
                assert!(w.try_find("warning").is_none());
                paste(w, cx, PHRASE);
                assert_eq!(w.find("warning").label(), Some(WARNING));
            }
            for id in ids {
                w.click(*id, cx);
                paste(w, cx, &hash);
                assert_eq!(w.find("warning").label(), Some(WARNING));
                w.click("cancel", cx);
                w.click("sync", cx);
            }
            w.click("cancel", cx);
        });
    }
}

#[gpui_kit::test]
fn failed_sync_keeps_the_saved_balance(cx: &mut TestAppContext) {
    let wallet = Wallet::snapshots("");
    let (window, _) = show(cx, reader(), Some(wallet.file()));
    let port = std::net::TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
        .port()
        .to_string();
    frame(cx, window, |w, cx| w.click(("profile", 1usize), cx));
    frame(cx, window, |w, cx| {
        w.click("sync", cx);
        paste(w, cx, &port);
        w.click("start-sync", cx);
    });
    frame(cx, window, |w, _| {
        assert!(
            w.find("not-updated")
                .label()
                .unwrap()
                .contains("Not updated")
        );
        assert!(
            w.find("balance")
                .label()
                .unwrap()
                .contains("18446744073709551617 wei")
        );
        assert!(
            w.find("coverage")
                .label()
                .unwrap()
                .contains("Last checked · 2024-12-31 23:59:59 UTC")
        );
    });
}

#[gpui_kit::test]
fn renders_only_visible_activity(cx: &mut TestAppContext) {
    let wallet=Wallet::snapshots("DELETE FROM tracked; DELETE FROM ledger;
        WITH RECURSIVE rows(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM rows WHERE i<100000)
        INSERT INTO ledger SELECT 'Bitcoin',printf('%064x',i),0,1000,'address',4,'confirmed',NULL FROM rows;");
    let (window, _) = show(cx, reader(), Some(wallet.file()));
    shell::RENDERED.set(0);
    frame(cx, window, |w, cx| w.click("activity", cx));
    frame(cx, window, |w, _| {
        assert!(w.find(("entry", 0usize)).visible());
        assert!(w.try_find(("entry", 100usize)).is_none());
        assert!(w.try_find(("entry", 99999usize)).is_none());
        let count = shell::RENDERED.get();
        assert!((1..=40).contains(&count), "{count} rows rendered");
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

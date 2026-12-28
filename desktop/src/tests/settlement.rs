use super::exchange::{import, offline, open, recorded, save, text};
use super::*;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdout, Stdio};
use std::time::Duration;

struct Node {
    child: Child,
    output: BufReader<ChildStdout>,
    port: String,
}
impl Node {
    fn new(wallet: &Wallet, scenario: &str) -> Self {
        let mut child = Command::new("python3")
            .current_dir(root())
            .args(["-m", "desktop.src.tests.settlement"])
            .arg(&wallet.dir)
            .arg(scenario)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut output = BufReader::new(child.stdout.take().unwrap());
        let mut port = String::new();
        output.read_line(&mut port).unwrap();
        assert!(!port.is_empty(), "{scenario}");
        Self {
            child,
            output,
            port: port.trim().into(),
        }
    }
    fn check(&mut self, action: &str, expected: usize) {
        writeln!(self.child.stdin.as_mut().unwrap(), "{action}").unwrap();
        let mut reply = String::new();
        self.output.read_line(&mut reply).unwrap();
        assert_eq!(reply.trim(), expected.to_string());
    }
}
impl Drop for Node {
    fn drop(&mut self) {
        self.child.stdin.take();
        let status = self.child.wait().unwrap();
        if !std::thread::panicking() {
            assert!(status.success());
        }
    }
}
fn click(cx: &mut TestAppContext, win: WindowHandle<Root>, id: &'static str) {
    frame(cx, win, |w, cx| w.click(id, cx));
}
fn set(cx: &mut TestAppContext, win: WindowHandle<Root>, id: &'static str, value: &str) {
    frame(cx, win, |w, cx| {
        w.click(id, cx);
        paste(w, cx, value);
    });
}
fn sign(cx: &mut TestAppContext, win: WindowHandle<Root>, wallet: &Wallet, name: &str) {
    save(cx, win, "export", wallet.dir.join(name));
    offline(wallet, Some(name));
    import(cx, win, wallet, &[&format!("{name}.signed")], false);
    assert!(text(cx, win, "saved").contains("Signatures match"));
    click(cx, win, "send");
    assert!(
        text(cx, win, "identity")
            .contains(wallet.result("plan", name)["identity"].as_str().unwrap())
    );
}
fn advance(cx: &mut TestAppContext) {
    cx.run_until_parked();
    cx.executor().advance_clock(Duration::from_secs(1));
    cx.run_until_parked();
}
fn confirm(cx: &mut TestAppContext, win: WindowHandle<Root>) {
    click(cx, win, "confirm-send");
    advance(cx);
}
fn status(cx: &mut TestAppContext, win: WindowHandle<Root>, value: &str) {
    assert!(
        text(cx, win, "outcome").ends_with(value),
        "{}",
        text(cx, win, "detail-status")
    );
}
fn reopen(cx: &mut TestAppContext, win: WindowHandle<Root>) {
    click(cx, win, "back");
    click(cx, win, "plans");
    frame(cx, win, |w, cx| {
        assert!(w.try_find(("review", 0usize)).is_none());
        w.click(("status", 0usize), cx);
    });
}
fn sends(wallet: &Wallet) -> usize {
    fs::read_to_string(wallet.dir.join("commands"))
        .unwrap()
        .lines()
        .filter(|s| *s == "submit-plan")
        .count()
}

fn allowances(cx: &mut TestAppContext, win: WindowHandle<Root>) {
    frame(cx, win, |w, cx| w.click(("allowances", 0usize), cx));
}

#[gpui_kit::test]
#[ignore = "requires requirements-test.txt and Anvil"]
fn grant_review_and_empty_allowances(cx: &mut TestAppContext) {
    let wallet = Wallet::new();
    let _node = Node::new(&wallet, "grant");
    let (win, _) = show_height(cx, Ok(recorded(&wallet)), Some(wallet.file()), 1024.);
    open(cx, win, 0);
    let review = text(cx, win, "approval");
    assert!(
        review.contains("Grant allowance")
            && review.contains("New allowance  1.234567 tokens")
            && review.contains("1234567 base units"),
        "{review}"
    );
    click(cx, win, "back");
    allowances(cx, win);
    assert!(text(cx, win, "no-allowances").contains("not checked"));
}

#[test]
#[ignore = "requires requirements-test.txt and Anvil"]
fn allowance_rows_must_match_the_open_token() {
    let wallet = Wallet::new();
    let _node = Node::new(&wallet, "allowances");
    let backend = recorded(&wallet);
    let db = wallet.file();
    let p = backend.profiles(&db).unwrap().remove(0);
    let mut account = backend
        .account(&db, &p, crate::backend::Family::Evm)
        .unwrap();
    assert_eq!(
        backend.allowances(&db, &p, &account, 0, None).unwrap()[0].amount,
        "0"
    );
    let mut other = p.clone();
    other.address = format!("0x{}", "aa".repeat(20));
    assert!(backend.allowances(&db, &other, &account, 0, None).is_err());
    std::sync::Arc::get_mut(&mut account).unwrap().tokens[0].contract = other.address;
    assert!(backend.allowances(&db, &p, &account, 0, None).is_err());
}

#[gpui_kit::test]
#[ignore = "requires the offline signer, requirements-test.txt and Anvil"]
fn allowance_evidence_is_not_a_receipt(cx: &mut TestAppContext) {
    let wallet = Wallet::new();
    let mut node = Node::new(&wallet, "noop");
    let (win, _) = show_height(cx, Ok(recorded(&wallet)), Some(wallet.file()), 1024.);
    open(cx, win, 0);
    sign(cx, win, &wallet, "grant");
    set(cx, win, "port", &node.port);
    confirm(cx, win);
    for (action, transaction, verdict) in [
        ("mine", "confirmed", "different"),
        ("unknown", "confirmed", "unknown"),
        ("failed", "failed", "failed"),
    ] {
        node.check(action, 1);
        click(cx, win, "refresh");
        status(cx, win, transaction);
        let result = text(cx, win, "allowance-result");
        assert!(
            result.starts_with(&format!("Allowance · {verdict}")),
            "{result}"
        );
    }
}

#[gpui_kit::test]
#[ignore = "requires the offline signer, requirements-test.txt and Anvil"]
fn revoke_allowance(cx: &mut TestAppContext) {
    let wallet = Wallet::new();
    let mut node = Node::new(&wallet, "allowances");
    let (win, _) = show_height(cx, Ok(recorded(&wallet)), Some(wallet.file()), 1024.);
    frame(cx, win, |w, cx| w.click(("profile", 0usize), cx));
    click(cx, win, "sync");
    set(cx, win, "port", &node.port);
    click(cx, win, "cancel");
    allowances(cx, win);
    assert!(text(cx, win, "allowance-token").contains("Only spenders you have checked"));
    frame(cx, win, |w, _| {
        assert_eq!(w.find("port").value(), Some(node.port.as_str()));
        assert!(
            w.find(("allowance", 0usize))
                .label()
                .unwrap()
                .contains("0 base units")
        );
        assert!(w.try_find(("revoke", 0usize)).is_none());
        assert!(
            w.find(("checked-spender", 0usize))
                .label()
                .unwrap()
                .contains("Stale")
        );
    });
    for bad in ["0x123", "0x0000000000000000000000000000000000000000"] {
        set(cx, win, "spender", bad);
        click(cx, win, "check-spender");
        assert!(text(cx, win, "warning").contains("nonzero spender"));
    }
    let spender = format!("0x{}", "ab".repeat(20));
    set(cx, win, "spender", &format!("0x{}", "cd".repeat(20)));
    frame(cx, win, |w, cx| {
        w.press("tab", cx);
        w.press("enter", cx);
    });
    frame(cx, win, |w, _| {
        let checked = w.find(("checked-spender", 1usize));
        assert!(
            checked.label().unwrap().contains("Unlimited")
                && checked.label().unwrap().contains("UTC")
        );
        assert!(
            w.find(("allowance", 1usize))
                .label()
                .unwrap()
                .contains(crate::backend::UNLIMITED)
        );
    });
    set(cx, win, "spender", &spender);
    click(cx, win, "check-spender");
    let closed = std::net::TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
        .port();
    set(cx, win, "port", &closed.to_string());
    click(cx, win, "check-spender");
    let reason = text(cx, win, "warning");
    assert!(
        reason.contains("Saved allowances") && reason.contains("node"),
        "{reason}"
    );
    set(cx, win, "port", &node.port);
    frame(cx, win, |w, cx| {
        let row = w.find(("allowance", 1usize));
        let saved = row.label().unwrap();
        assert!(
            saved.contains(&spender)
                && saved.contains("1.234567 tokens")
                && saved.contains("1234567 base units"),
            "{saved}"
        );
        w.click(("revoke", 1usize), cx);
    });
    for (field, value) in [
        ("plan", "revoke"),
        ("priority", "2"),
        ("rate", "30"),
        ("cap", "0.01"),
    ] {
        set(cx, win, field, value);
    }
    click(cx, win, "prepare");
    let review = text(cx, win, "approval");
    for item in [
        "Revoke allowance",
        &spender,
        "1234567 base units",
        "New allowance  0 tokens",
        "Nonce 0",
        "Gas limit 100000",
        "2000000000 wei",
        "30000000000 wei",
    ] {
        assert!(review.contains(item), "{review}");
    }
    assert!(text(cx, win, "fee").contains("Fee cap  0.01 ETH"));
    sign(cx, win, &wallet, "revoke");
    confirm(cx, win);
    status(cx, win, "submitted");
    assert!(text(cx, win, "allowance-result").contains("not verified"));
    node.check("mine", 1);
    click(cx, win, "refresh");
    status(cx, win, "confirmed");
    let result = text(cx, win, "allowance-result");
    assert!(
        result.contains("Allowance · set") && result.contains("Observed 0 tokens  ·  0 base units"),
        "{result}"
    );
    click(cx, win, "back");
    allowances(cx, win);
    frame(cx, win, |w, _| {
        let row = w.find(("allowance", 1usize));
        let saved = row.label().unwrap();
        assert!(
            saved.contains(&spender)
                && saved.contains("0 tokens")
                && saved.contains("0 base units")
        );
        assert!(w.try_find(("revoke", 1usize)).is_none());
    });
}

#[gpui_kit::test]
fn reopened_payment_shows_saved_check_time(cx: &mut TestAppContext) {
    let wallet = Wallet::snapshots(&format!(
        "CREATE TABLE evm_plans(id,name,sender,raw,state,refreshed_at);
         INSERT INTO evm_plans SELECT 'known',name,lower(address),'{raw}','pending',1735689599
           FROM profiles WHERE name='Ethereum';
         INSERT INTO evm_plans SELECT 'unknown',name,lower(address),'{raw}','pending',NULL
           FROM profiles WHERE name='Ethereum';
         CREATE TABLE evm_attempts(plan,txid);
         INSERT INTO evm_attempts VALUES('known','hash1'),('unknown','hash2');",
        raw = review::RAW
    ));
    for (index, expected) in [
        (0usize, "Last checked · 2024-12-31 23:59:59 UTC"),
        (1, "Saved status. Last check time unknown."),
    ] {
        let (win, _) = show(cx, reader(), Some(wallet.file()));
        frame(cx, win, |w, cx| w.click(("profile", 1usize), cx));
        click(cx, win, "plans");
        frame(cx, win, |w, cx| w.click(("status", index), cx));
        assert_eq!(text(cx, win, "checked"), expected);
    }
}

#[gpui_kit::test]
#[ignore = "requires the offline signer, requirements-test.txt and Anvil"]
fn closed_port_retains_signatures_for_keyboard_confirmation(cx: &mut TestAppContext) {
    let wallet = Wallet::new();
    let mut node = Node::new(&wallet, "keyboard");
    let (win, _) = show(cx, Ok(recorded(&wallet)), Some(wallet.file()));
    open(cx, win, 0);
    sign(cx, win, &wallet, "rent");
    frame(cx, win, |w, cx| w.press("enter", cx));
    advance(cx);
    assert_eq!(sends(&wallet), 0);
    let closed = std::net::TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
        .port();
    set(cx, win, "port", &closed.to_string());
    confirm(cx, win);
    assert_eq!(
        text(cx, win, "warning"),
        "The payment was not sent. Check the node and port."
    );
    node.check("count", 0);
    assert_eq!(sends(&wallet), 1);
    click(cx, win, "send");
    set(cx, win, "port", &node.port);
    frame(cx, win, |w, cx| {
        w.press("tab", cx);
        w.press("tab", cx);
        w.press("enter", cx);
        w.press("enter", cx);
    });
    advance(cx);
    assert_eq!(sends(&wallet), 1);
    node.check("count", 0);
    frame(cx, win, |w, cx| w.press("enter", cx));
    advance(cx);
    status(cx, win, "submitted");
    node.check("count", 1);
    assert_eq!(sends(&wallet), 2);
}

#[gpui_kit::test]
#[ignore = "requires the offline signer, requirements-test.txt and Anvil"]
fn lost_reply_reorg_and_explicit_retry(cx: &mut TestAppContext) {
    let wallet = Wallet::new();
    let mut node = Node::new(&wallet, "lost");
    let backend = recorded(&wallet);
    let (win, _) = show(cx, Ok(backend.clone()), Some(wallet.file()));
    open(cx, win, 0);
    sign(cx, win, &wallet, "rent");
    set(cx, win, "port", &node.port);
    frame(cx, win, |w, cx| {
        w.press("enter", cx);
        w.double_click("confirm-send", cx);
    });
    advance(cx);
    node.check("count", 0);
    assert_eq!(sends(&wallet), 0);
    confirm(cx, win);
    status(cx, win, "uncertain");
    assert_eq!(text(cx, win, "notice"), crate::backend::UNKNOWN);
    let log = wallet.dir.join("commands");
    let offset = fs::metadata(&log).unwrap().len() as usize;
    reopen(cx, win);
    status(cx, win, "uncertain");
    let (win, _) = show(cx, Ok(backend), Some(wallet.file()));
    frame(cx, win, |w, cx| w.click(("profile", 0usize), cx));
    click(cx, win, "plans");
    frame(cx, win, |w, cx| w.click(("status", 0usize), cx));
    status(cx, win, "uncertain");
    set(cx, win, "port", &node.port);
    click(cx, win, "refresh");
    status(cx, win, "submitted");
    node.check("mine", 1);
    click(cx, win, "refresh");
    status(cx, win, "confirmed");
    node.check("reorg", 1);
    click(cx, win, "refresh");
    status(cx, win, "uncertain");
    for op in fs::read_to_string(log).unwrap()[offset..].lines() {
        assert!(
            matches!(
                op,
                "list" | "tokens" | "evm-show" | "payments" | "outcome" | "evm-status"
            ),
            "{op}"
        );
    }
    assert_eq!(sends(&wallet), 1);
    click(cx, win, "retry");
    import(cx, win, &wallet, &["rent.signed"], false);
    click(cx, win, "send");
    node.check("count", 1);
    confirm(cx, win);
    status(cx, win, "submitted");
    node.check("fail", 2);
    click(cx, win, "refresh");
    status(cx, win, "failed");
    assert_eq!(sends(&wallet), 2);
}

#[gpui_kit::test]
#[ignore = "requires the offline signer, requirements-test.txt and Anvil"]
fn changed_plan_blocks_import_and_send(cx: &mut TestAppContext) {
    let wallet = Wallet::new();
    let mut node = Node::new(&wallet, "changed");
    let (win, _) = show(cx, Ok(recorded(&wallet)), Some(wallet.file()));
    open(cx, win, 0);
    sign(cx, win, &wallet, "rent");
    set(cx, win, "port", &node.port);
    review::sql(
        &wallet,
        "UPDATE evm_plans SET raw=replace(raw,'12121212','14141414')",
    );
    confirm(cx, win);
    assert!(text(cx, win, "refused").contains("plan changed"));
    click(cx, win, "back");
    open(cx, win, 0);
    import(cx, win, &wallet, &["rent.signed"], false);
    assert!(text(cx, win, "exchange-error").contains("plan"));
    assert_eq!(sends(&wallet), 0);
    node.check("count", 0);
}

#[gpui_kit::test]
#[ignore = "requires the offline signer and requirements-test.txt"]
fn replay_payments(cx: &mut TestAppContext) {
    for scenario in ["sol", "core", "expired"] {
        let wallet = Wallet::new();
        let mut node = Node::new(&wallet, scenario);
        let (win, _) = show_height(cx, Ok(recorded(&wallet)), Some(wallet.file()), 1024.);
        open(cx, win, 0);
        sign(cx, win, &wallet, "rent");
        set(cx, win, "port", &node.port);
        confirm(cx, win);
        if scenario == "expired" {
            status(cx, win, "expired");
            click(cx, win, "new_plan");
            frame(cx, win, |w, _| {
                assert_eq!(w.find(("amount", 0usize)).value(), Some("0.00001"));
            });
            node.check("count", 0);
        } else {
            status(cx, win, "submitted");
            click(cx, win, "refresh");
            status(cx, win, "finalized");
            reopen(cx, win);
            status(cx, win, "finalized");
            node.check("count", 1);
        }
        assert_eq!(sends(&wallet), 1);
    }
}

#[gpui_kit::test]
#[ignore = "requires the offline signer, requirements-test.txt, Anvil and Bitcoin Core"]
fn fee_changes_need_new_signatures(cx: &mut TestAppContext) {
    for (scenario, action) in [
        ("speed_up", "speed_up"),
        ("cancel", "cancel"),
        ("bump", "bump"),
        ("child_fee", "child_fee"),
        ("grant", "speed_up"),
        ("grant", "cancel"),
    ] {
        let wallet = Wallet::new();
        let mut node = Node::new(&wallet, scenario);
        let (win, _) = show_height(cx, Ok(recorded(&wallet)), Some(wallet.file()), 1024.);
        open(cx, win, 0);
        sign(
            cx,
            win,
            &wallet,
            if scenario == "grant" { "grant" } else { "rent" },
        );
        set(cx, win, "port", &node.port);
        let btc = matches!(scenario, "bump" | "child_fee");
        if btc {
            click(cx, win, "cookie");
            cx.run_until_parked();
            cx.simulate_path_prompt_response(|_| Some(vec![wallet.dir.join("regtest/.cookie")]));
        }
        confirm(cx, win);
        status(cx, win, "submitted");
        node.check("count", 1);
        if btc {
            set(cx, win, "wallet", "watch");
            set(cx, win, "gap", "3");
            click(cx, win, "refresh");
            status(cx, win, "submitted");
        }
        click(cx, win, action);
        if scenario == "child_fee" {
            set(cx, win, "vout", "1");
        }
        set(cx, win, "plan", "second");
        if !btc {
            set(cx, win, "priority", "3");
        }
        set(cx, win, "rate", if btc { "800" } else { "40" });
        set(cx, win, "cap", if btc { "1200" } else { "0.01" });
        click(cx, win, "change-fee");
        assert!(text(cx, win, "saved").contains("second"));
        if scenario == "grant" {
            frame(cx, win, |w, _| {
                assert_eq!(w.try_find("approval").is_some(), action == "speed_up")
            });
        }
        frame(cx, win, |w, _| assert!(w.try_find("send").is_none()));
        sign(cx, win, &wallet, "second");
        confirm(cx, win);
        status(cx, win, "submitted");
        node.check("mine", if btc { 0 } else { 2 });
        click(cx, win, "refresh");
        status(cx, win, "confirmed");
        if scenario == "grant" && action == "speed_up" {
            assert!(text(cx, win, "allowance-result").contains("Allowance · set"));
        }
        reopen(cx, win);
        status(
            cx,
            win,
            if scenario == "child_fee" {
                "confirmed"
            } else {
                "replaced"
            },
        );
        frame(cx, win, |w, _| {
            assert!(
                w.find(("related", 0usize))
                    .label()
                    .unwrap()
                    .contains("second")
            )
        });
        assert_eq!(sends(&wallet), 2);
    }
}

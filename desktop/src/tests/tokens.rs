use super::*;
use serde_json::{Value, json};
use std::net::TcpListener;

const SOURCE: &str = "11111111111111111111111111111111";
const MINT: &str = "So11111111111111111111111111111111111111112";
const DEVNET: &str = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";

fn spl(mint: &str, decimals: u8) -> Value {
    let program = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
    json!({"context":{"slot":512},"value":[
        {"owner":program,"space":82,"data":{"parsed":{"type":"mint","info":{"decimals":6,"isInitialized":true}}}},
        {"owner":program,"space":165,"data":{"parsed":{"type":"account","info":{
            "state":"initialized","mint":mint,"owner":"HAgk14JpMQLgt6rVgv7cBQFJWFto5Dqxi472uT3DKpqk",
            "tokenAmount":{"amount":"7654321","decimals":decimals}
        }}}}
    ]})
}

fn refresh(cx: &mut TestAppContext, window: WindowHandle<Root>, i: usize, results: Vec<Value>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port().to_string();
    let server = replies(listener, results);
    frame(cx, window, |w, cx| {
        w.click(("refresh-token", i), cx);
        paste(w, cx, &port);
        w.click("start-sync", cx);
    });
    cx.run_until_parked();
    server.join().unwrap();
}

#[gpui_kit::test]
fn spl_refresh_and_reopen(cx: &mut TestAppContext) {
    let wallet = Wallet::snapshots(&format!(
        "UPDATE spl SET account='{SOURCE}'; CREATE UNIQUE INDEX spl_id ON spl(name,id);"
    ));
    let (window, _) = show_height(
        cx,
        Ok(exchange::recorded(&wallet)),
        Some(wallet.file()),
        980.,
    );
    frame(cx, window, |w, cx| w.click(("profile", 4usize), cx));
    let old = wallet.result("tokens", "Solana");
    for (results, reason) in [
        (vec![], "local node"),
        (vec![json!("wrong")], "Wrong Solana cluster"),
        (vec![json!(DEVNET), spl(SOURCE, 6)], "Wrong SPL mint"),
        (vec![json!(DEVNET), spl(MINT, 7)], "decimals"),
    ] {
        refresh(cx, window, 0, results);
        frame(cx, window, |w, _| {
            let alert = w.find(("token-error", 0usize));
            let error = alert.label().unwrap();
            assert!(
                error.contains("Old balance") && error.contains(reason),
                "{error}"
            );
            let row = w.find(("token", 0usize));
            let text = row.label().unwrap();
            assert!(text.contains("1.234567 tokens") && text.contains("2025-03-01 00:00:00 UTC"));
        });
        assert_eq!(wallet.result("tokens", "Solana"), old);
    }
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port().to_string();
    let server = replies(listener, [json!(DEVNET), spl(MINT, 6)]);
    frame(cx, window, |w, cx| {
        w.click("sync", cx);
        paste(w, cx, &port);
        w.click("cancel", cx);
        assert_eq!(
            w.find(("refresh-token", 0usize)).label(),
            Some("Refresh coin…")
        );
        w.click(("refresh-token", 0usize), cx);
        let detail = w.find("refresh-detail");
        let text = detail.label().unwrap();
        assert!(text.contains("Solana devnet") && text.contains(MINT) && text.contains(SOURCE));
        assert_eq!(w.find("start-sync").label(), Some("Refresh"));
        w.press("tab", cx);
        w.key_down("enter", true, cx);
        assert!(w.try_find("start-sync").is_some());
        w.press("enter", cx);
        w.press("enter", cx);
        assert!(w.find("stop").visible());
        w.click(("profile", 1usize), cx);
    });
    let mut saved = String::new();
    frame(cx, window, |w, cx| {
        assert!(w.try_find(("token-error", 0usize)).is_none());
        saved = w.find(("token", 0usize)).label().unwrap().to_owned();
        assert!(
            saved.contains("7.654321 tokens")
                && saved.contains("Last checked")
                && !saved.contains("2025-03-01")
        );
        assert_eq!(w.find(("slot", 0usize)).label(), Some("Finalized slot 512"));
        w.click(("profile", 1usize), cx);
    });
    server.join().unwrap();
    frame(cx, window, |w, _| {
        assert!(w.find("balance").label().unwrap().contains("ETH"))
    });
    let commands = fs::read_to_string(wallet.dir.join("commands")).unwrap();
    assert_eq!(commands.lines().filter(|s| *s == "sol-token").count(), 5);
    let (reopened, _) = show(cx, reader(), Some(wallet.file()));
    frame(cx, reopened, |w, cx| w.click(("profile", 4usize), cx));
    frame(cx, reopened, |w, _| {
        assert_eq!(w.find(("token", 0usize)).label(), Some(saved.as_str()))
    });
}

#[gpui_kit::test]
fn erc20_errors_stay_with_their_token(cx: &mut TestAppContext) {
    let wallet = Wallet::snapshots(
        "UPDATE erc20 SET id='base' WHERE scale='-';
        UPDATE erc20 SET scale='6' WHERE id='coin';
        CREATE UNIQUE INDEX erc20_id ON erc20(name,id);
        ALTER TABLE erc20 ADD COLUMN refreshed_at INTEGER DEFAULT 1740787200;",
    );
    let (window, _) = show_height(cx, reader(), Some(wallet.file()), 1200.);
    frame(cx, window, |w, cx| w.click(("profile", 1usize), cx));
    let word = |n: u32| json!(format!("0x{n:064x}"));
    let mut replies = vec![
        json!("0xaa36a7"),
        json!({"hash":word(12)}),
        json!({"hash":word(100)}),
    ];
    let old = wallet.result("tokens", "Ethereum");
    frame(cx, window, |w, cx| {
        assert!(
            w.find(("different-block", 1usize))
                .label()
                .unwrap()
                .contains("before you pay")
        );
        w.click(("refresh-token", 1usize), cx);
        let detail = w.find("refresh-detail");
        let text = detail.label().unwrap();
        assert!(
            text.contains("Ethereum sepolia")
                && text.contains(old["tokens"][1]["contract"].as_str().unwrap())
        );
        w.click("cancel", cx);
    });
    let mut changed = replies.clone();
    changed.push(word(7));
    refresh(cx, window, 1, changed);
    frame(cx, window, |w, _| {
        assert!(
            w.find(("token-error", 1usize))
                .label()
                .unwrap()
                .contains("Token decimals changed")
        );
        assert!(
            w.find(("token", 1usize))
                .label()
                .unwrap()
                .contains("2025-03-01")
        );
    });
    assert_eq!(wallet.result("tokens", "Ethereum"), old);
    refresh(cx, window, 0, vec![json!("0x1")]);
    replies.extend([word(6), word(7654321)]);
    refresh(cx, window, 1, replies);
    frame(cx, window, |w, cx| {
        let error = w.find(("token-error", 0usize));
        let text = error.label().unwrap();
        assert!(text.contains("Old balance") && text.contains("Wrong EVM chain"));
        assert!(w.try_find(("token-error", 1usize)).is_none());
        assert!(w.try_find(("different-block", 1usize)).is_none());
        let row = w.find(("token", 1usize));
        let text = row.label().unwrap();
        assert!(
            text.contains("7.654321 tokens")
                && text.contains("Last checked")
                && !text.contains("2025-03-01")
        );
        w.click(("pay-token", 1usize), cx);
        assert!(w.find("asset").label().unwrap().contains("7.654321 tokens"));
    });
    let new = wallet.result("tokens", "Ethereum");
    assert_eq!(new["tokens"][0], old["tokens"][0]);
    assert_ne!(
        new["tokens"][1]["refreshed_at"],
        old["tokens"][1]["refreshed_at"]
    );
}

use super::*;
use serde_json::json;

const TO: &str = "0x1111111111111111111111111111111111111111";
pub(super) const RAW: &str =
    "0x02ea83aa36a7070214825208941111111111111111111111111111111111111111880de0b6b3a764000180c0";

fn wallet() -> Wallet {
    Wallet::snapshots(&format!("CREATE TABLE evm_plans(id TEXT PRIMARY KEY,name TEXT,sender TEXT,genesis TEXT,raw TEXT,state TEXT,nonce TEXT);
        INSERT INTO evm_plans SELECT 'rent',name,lower(address),genesis,'{RAW}','prepared','7' FROM profiles JOIN evm_accounts USING(name) WHERE name='Ethereum';
        CREATE TABLE previews(plan TEXT PRIMARY KEY,identity TEXT,at INTEGER,report TEXT);"))
}

pub(super) fn sql(w: &Wallet, query: &str) {
    assert!(
        Command::new("sqlite3")
            .arg(w.file())
            .arg(query)
            .status()
            .unwrap()
            .success()
    );
}

fn open(cx: &mut TestAppContext, wallet: &Wallet) -> WindowHandle<Root> {
    let (window, _) = show(cx, reader(), Some(wallet.file()));
    frame(cx, window, |w, cx| w.click(("profile", 1usize), cx));
    frame(cx, window, |w, cx| w.click("plans", cx));
    frame(cx, window, |w, cx| {
        assert_eq!(w.find(("review", 0usize)).label(), Some("Review rent"));
        w.click(("review", 0usize), cx);
    });
    window
}

#[gpui_kit::test]
fn payments_use_one_read_and_isolate_damage(cx: &mut TestAppContext) {
    let wallet = wallet();
    sql(
        &wallet,
        "INSERT INTO evm_plans SELECT 'bad',name,sender,genesis,'0x02ff',state,'8' FROM evm_plans",
    );
    let (window, _) = show(cx, Ok(exchange::recorded(&wallet)), Some(wallet.file()));
    frame(cx, window, |w, cx| w.click(("profile", 1usize), cx));
    cx.run_until_parked();
    let log = wallet.dir.join("commands");
    let offset = fs::metadata(&log).unwrap().len() as usize;
    frame(cx, window, |w, cx| w.click("plans", cx));
    frame(cx, window, |w, cx| {
        assert_eq!(&fs::read_to_string(log).unwrap()[offset..], "payments\n");
        assert_eq!(
            w.find(("payment", 0usize)).label(),
            Some("bad · Cannot read this payment.")
        );
        assert!(w.try_find(("review", 0usize)).is_none());
        assert!(w.try_find(("status", 0usize)).is_none());
        assert_eq!(w.find(("payment", 1usize)).label(), Some("rent · unsent"));
        w.click(("review", 1usize), cx);
    });
    frame(cx, window, |w, _| {
        assert!(w.find(("output", 0usize)).label().unwrap().contains(TO));
    });
}

#[gpui_kit::test]
fn base_review_separates_estimates_from_execution(cx: &mut TestAppContext) {
    let wallet = wallet();
    sql(
        &wallet,
        "UPDATE profiles SET chain='base',network='mainnet' WHERE name='Ethereum';
         DELETE FROM erc20;
         ALTER TABLE evm_plans ADD COLUMN fee_cap TEXT;
         ALTER TABLE evm_plans ADD COLUMN block TEXT;
         UPDATE evm_plans SET block=printf('0x%064x',100),fee_cap='160000',
            raw='0x02e2822105070102830138809444444444444444444444444444444444444444442a80c0';
         CREATE TABLE base_fees AS SELECT id AS plan,raw,block,printf('0x%064x',27) AS data,
            printf('0x%064x',3) AS operator FROM evm_plans;",
    );
    let window = open(cx, &wallet);
    frame(cx, window, |w, _| {
        let text = w.find("fee").label().unwrap().to_owned();
        assert!(text.contains("Maximum execution fee") && text.contains("160000 wei"));
        assert!(text.contains("L1 data estimate  27 wei"));
        assert!(text.contains("Operator estimate  3 wei"));
        assert!(text.contains("Estimated total  160030 wei"));
        assert!(!text.contains("Maximum fee"));
    });
}

#[gpui_kit::test]
fn recheck_refuses_a_replaced_plan(cx: &mut TestAppContext) {
    let wallet = wallet();
    let window = open(cx, &wallet);
    let plan = wallet.result("plan", "rent");
    let backend = reader().unwrap();
    let profile = &backend.profiles(&wallet.file()).unwrap()[1];
    let reviewed = backend
        .review(&wallet.file(), profile, "rent", None, None)
        .unwrap();
    assert!(reviewed.may_export(plan["identity"].as_str().unwrap()));
    frame(cx, window, |w, _| {
        assert_eq!(
            w.find(("output", 0usize)).label(),
            Some(
                format!("Recipient  {TO}\n1.000000000000000001 ETH  ·  1000000000000000001 wei")
                    .as_str()
            )
        );
        assert_eq!(
            w.find("fee").label(),
            Some("Maximum fee  0.00000000000042 ETH  ·  420000 wei")
        );
        assert!(
            w.find("simulation")
                .label()
                .unwrap()
                .contains("No simulation")
        );
        assert!(
            w.find(("check", 0usize))
                .label()
                .unwrap()
                .contains("Fixed by what you sign")
        );
        assert!(
            w.find(("check", 2usize))
                .label()
                .unwrap()
                .contains("Checked against this wallet")
        );
        assert!(
            w.find("identity")
                .label()
                .unwrap()
                .contains(reviewed.identity())
        );
    });
    sql(
        &wallet,
        "UPDATE evm_plans SET raw=replace(raw,'000180c0','000280c0')",
    );
    let replacement = wallet.result("plan", "rent");
    assert!(!reviewed.may_export(replacement["identity"].as_str().unwrap()));
    frame(cx, window, |w, cx| w.click("recheck", cx));
    frame(cx, window, |w, _| {
        assert!(w.find("refused").label().unwrap().contains("plan changed"))
    });
}

#[gpui_kit::test]
fn simulate_on_loopback(cx: &mut TestAppContext) {
    let wallet = wallet();
    let window = open(cx, &wallet);
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port().to_string();
    let server = replies(
        listener,
        [
            json!("0xaa36a7"),
            json!({"hash": format!("0x{:064x}", 12)}),
            json!({}),
        ],
    );
    frame(cx, window, |w, cx| {
        w.click("port", cx);
        paste(w, cx, &port);
        w.click("simulate", cx);
    });
    frame(cx, window, |w, _| {
        assert!(
            w.find("simulation")
                .label()
                .unwrap()
                .contains("The node did not identify the latest block.")
        );
        assert!(!w.find("saved").label().unwrap().contains("Export blocked"));
    });
    server.join().unwrap();
    let stored = wallet.result("preview", "rent");
    assert_eq!(stored["binding"], "current");
    sql(
        &wallet,
        "CREATE TRIGGER refuse BEFORE INSERT ON previews BEGIN SELECT RAISE(ABORT, 'blocked'); END;",
    );
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port().to_string();
    let server = replies(
        listener,
        [
            json!("0xaa36a7"),
            json!({"hash": format!("0x{:064x}", 12)}),
            json!({}),
        ],
    );
    frame(cx, window, |w, cx| {
        w.click("port", cx);
        paste(w, cx, &port);
        w.click("simulate", cx);
    });
    frame(cx, window, |w, _| {
        assert!(
            w.find("simulation-error")
                .label()
                .unwrap()
                .contains("Cannot save the preview")
        );
        assert!(
            w.find("simulation")
                .label()
                .unwrap()
                .contains("The node did not identify the latest block.")
        );
        assert!(!w.find("saved").label().unwrap().contains("Export blocked"));
    });
    server.join().unwrap();
    assert_eq!(wallet.result("preview", "rent"), stored);
}

#[gpui_kit::test]
fn simulation_errors_keep_the_payment(cx: &mut TestAppContext) {
    let wallet = wallet();
    let window = open(cx, &wallet);
    let backend = reader().unwrap();
    let profile = &backend.profiles(&wallet.file()).unwrap()[1];
    let plan = wallet.result("plan", "rent");
    let identity = plan["identity"].as_str().unwrap();
    for (wrong_chain, why) in [
        (false, "No valid reply from the local node"),
        (true, "wrong network"),
    ] {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port().to_string();
        let server = wrong_chain.then(move || replies(listener, [json!("0x1"), json!("0x1")]));
        let reviewed = backend
            .review(&wallet.file(), profile, "rent", Some(identity), Some(&port))
            .unwrap();
        assert!(reviewed.may_export(identity));
        frame(cx, window, |w, cx| {
            w.click("port", cx);
            paste(w, cx, &port);
            w.click("simulate", cx);
        });
        frame(cx, window, |w, _| {
            let error = w.find("simulation-error");
            let text = error.label().unwrap();
            assert!(
                text.contains("The simulation did not run.") && text.contains(why),
                "{text}"
            );
            assert!(w.find(("output", 0usize)).label().unwrap().contains(TO));
            assert!(w.find("identity").label().unwrap().contains(identity));
            assert!(!w.find("saved").label().unwrap().contains("Export blocked"));
        });
        if let Some(server) = server {
            server.join().unwrap();
        }
    }
}

#[gpui_kit::test]
fn stored_simulations(cx: &mut TestAppContext) {
    let wallet = wallet();
    let id = wallet.result("plan", "rent")["identity"]
        .as_str()
        .unwrap()
        .to_owned();
    let window = open(cx, &wallet);
    for (status, reason) in [
        ("partial", None),
        ("failed", Some("Payment reverted.")),
        ("unavailable", Some("The node cannot simulate.")),
        ("mismatch", None),
    ] {
        let mut report = json!({"version":1,"plan":"rent","fee":{"max":"420000"},"status":status,"reason":reason,"point":null,"changes":[],"missing":[]});
        if reason.is_none() {
            let asset = json!({"kind":"native","id":null,"decimals":18});
            report["point"] = json!({"kind":"block","id":format!("0x{:064x}",99),"height":"9"});
            report["changes"] = json!([{"account":ADDRESS.to_lowercase(),"role":"sender","asset":asset,"before":"13","after":"4","delta":"-9"}]);
            report["missing"] =
                json!([{"account":TO,"asset":asset,"reason":"Balance not returned."}]);
            report["status"] = json!("partial");
        }
        let identity = if status == "mismatch" {
            "0".repeat(64)
        } else {
            id.clone()
        };
        sql(
            &wallet,
            &format!(
                "INSERT OR REPLACE INTO previews VALUES('rent','{identity}',strftime('%s','now')-300,'{report}')"
            ),
        );
        frame(cx, window, |w, cx| w.click("recheck", cx));
        frame(cx, window, |w, _| {
            let simulation = w.find("simulation");
            let text = simulation.label().unwrap();
            assert_eq!(
                w.find("saved").label().unwrap().contains("Export blocked"),
                matches!(status, "failed" | "mismatch")
            );
            if status == "partial" {
                assert!(
                    text.contains("Partial") && text.contains("Stale") && text.contains("min ago"),
                    "{text}"
                );
                assert!(
                    w.find(("delta", 0usize))
                        .label()
                        .unwrap()
                        .contains("Change  -0.000000000000000009 ETH  ·  -9 wei\nBefore  0.000000000000000013 ETH  ·  13 wei\nAfter  0.000000000000000004 ETH  ·  4 wei")
                );
                assert_eq!(
                    w.find(("missing", 0usize)).label(),
                    Some(
                        format!("Recipient  {TO} · ETH\nMissing balance. Balance not returned.")
                            .as_str()
                    )
                );
            } else if status == "mismatch" {
                assert!(text.contains("Stale"));
                assert!(w.try_find(("delta", 0usize)).is_none());
            } else {
                assert!(text.contains(reason.unwrap()), "{text}");
            }
        });
    }
}

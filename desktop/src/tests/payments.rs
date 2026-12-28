use super::*;
use crate::backend::{Details, Family, Kind, Prepare};
use serde_json::{Value, json};
use std::net::TcpListener;

const TO: &str = "0x1111111111111111111111111111111111111111";
const HASH: &str = "HAgk14JpMQLgt6rVgv7cBQFJWFto5Dqxi472uT3DKpqk";
const SOL: &str = "So11111111111111111111111111111111111111112";
const TX: &str = "ef4d97180072c44887f0cac802daa9d660e79c6e87c9ef2b9d508a397b616d53";

#[test]
fn composition_never_submits() {
    use std::os::unix::fs::PermissionsExt;
    let wallet = Wallet::snapshots("DELETE FROM erc20 WHERE scale='-';");
    install(
        &root().join("sigmoid-view"),
        &wallet.dir.join("sigmoid-view"),
    );
    let script = wallet.dir.join("source");
    fs::write(
        &script,
        r#"#!/bin/sh
log="${0%/*}/commands"
if [ "$1" = units ]; then
    echo units >> "$log"
    if [ "$2" = evm ]; then echo 0x1; else echo 1; fi
    exit 0
fi
echo "$3" >> "$log"
if [ "$3" = evm-prepare ]; then
    echo 0x02ea83aa36a7070214825208941111111111111111111111111111111111111111880de0b6b3a764000180c0
    exit 0
fi
if [ "$3" = sol-prepare ]; then
    echo 'not a transaction'
    exit 0
fi
echo 'Test refusal' >&2
exit 1
"#,
    )
    .unwrap();
    fs::set_permissions(&script, fs::Permissions::from_mode(0o700)).unwrap();
    install(&script, &wallet.dir.join("sigmoid-wallet"));
    let backend = Backend::in_dir(&wallet.dir).unwrap();
    let db = wallet.file();
    let profiles = backend.profiles(&db).unwrap();
    for (index, family, kind) in [
        (0, Family::Bitcoin, Kind::Bitcoin),
        (1, Family::Evm, Kind::Native),
        (1, Family::Evm, Kind::Erc20),
        (2, Family::Evm, Kind::Deposit),
        (2, Family::Core, Kind::Spot),
        (4, Family::Solana, Kind::Sol),
        (4, Family::Solana, Kind::Spl),
    ] {
        let p = &profiles[index];
        let token = if matches!(kind, Kind::Erc20 | Kind::Spl) {
            backend.account(&db, p, family).unwrap().tokens[0].identity()
        } else {
            None
        };
        let details = match family {
            Family::Bitcoin => Details::Bitcoin {
                cookie: "/cookie".into(),
                rate: "2".into(),
                only: vec![format!("{TX}:0")],
            },
            Family::Evm => Details::Evm {
                priority: "1".into(),
                price: "2".into(),
                token,
            },
            Family::Solana => Details::Solana {
                blockhash: HASH.into(),
                token,
            },
            Family::Core => Details::Spot,
        };
        let request = Prepare {
            kind,
            port: "8000".into(),
            plan: "rent".into(),
            recipients: vec![(TO.into(), "1".into())],
            cap: "0".into(),
            details,
        };
        let result = backend.prepare(&db, p, family, request);
        match kind {
            Kind::Native => assert_eq!(result, Ok("rent".into())),
            Kind::Sol => {
                assert!(matches!(result,Err(Error::Write(e)) if e.contains("Could not verify")))
            }
            _ => assert_eq!(result, Err(Error::Write("Test refusal".into()))),
        }
    }
    let durable = Prepare {
        kind: Kind::Sol,
        port: "8000".into(),
        plan: "delayed".into(),
        recipients: vec![(SOL.into(), "1".into())],
        cap: "0.000005".into(),
        details: Details::Solana {
            blockhash: "nonce:work".into(),
            token: None,
        },
    };
    assert!(matches!(
        backend.prepare(&db, &profiles[4], Family::Solana, durable),
        Err(Error::Write(message)) if message.contains("command line")
    ));
    let log = fs::read_to_string(wallet.dir.join("commands")).unwrap();
    assert_eq!(
        log.lines().filter(|c| *c != "units").collect::<Vec<_>>(),
        [
            "prepare",
            "evm-prepare",
            "evm-token-prepare",
            "hyper-deposit",
            "hyper-prepare",
            "sol-prepare",
            "sol-token-prepare"
        ]
    );
}

#[test]
fn exact_units_and_ranges() {
    for (kind, scale, text, expected) in [
        ("evm", "18", "0.000000000000000001", Some("0x1")),
        ("evm", "6", "1.23", Some("0x12c4b0")),
        ("evm", "0", "0", Some("0x0")),
        (
            "sol",
            "0",
            "18446744073709551615",
            Some("18446744073709551615"),
        ),
        ("sol", "0", "18446744073709551616", None),
        ("sol", "6", "1.0000000", None),
        ("sol", "6", "1e3", None),
        ("evm", "18", "-1", None),
        ("evm", "18", "1.2.3", None),
        ("evm", "18", "1.", None),
        (
            "evm",
            "0",
            "115792089237316195423570985008687907853269984665640564039457584007913129639936",
            None,
        ),
    ] {
        let result = Command::new(root().join("sigmoid-wallet"))
            .args(["units", kind, scale, text])
            .output()
            .unwrap();
        assert_eq!(
            result.status.success(),
            expected.is_some(),
            "{text}: {result:?}"
        );
        assert_eq!(
            String::from_utf8(result.stdout).unwrap().trim_end(),
            expected.unwrap_or(""),
            "{text}"
        );
    }
}

fn bitcoin() -> Wallet {
    let wallet = Wallet::snapshots(&format!(
        r#"
UPDATE profiles SET network='regtest',address='{FIRST}',path='m/84''/1''/0''/0/0' WHERE name='Bitcoin';
UPDATE ledger SET address='{FIRST}',txid='{TX}' WHERE status='confirmed';
CREATE TABLE descriptors(name,receive,change);
INSERT INTO descriptors VALUES('Bitcoin','{}','{}');
CREATE TABLE activity(desc,address,idx);
INSERT INTO activity VALUES('{}','{FIRST}',0);
CREATE TABLE journal(name,txid,doc);
INSERT INTO journal VALUES('Bitcoin','{TX}',json_object('hex','020000000111111111111111111111111111111111111111111111111111111111111111110000000000ffffffff0115cd5b07000000001600147a95dd8131933db47ab51e25b82d4a5353d1019b00000000'));
"#,
        RECEIVE.replace('\'', "''"),
        CHANGE.replace('\'', "''"),
        RECEIVE.replace('\'', "''")
    ));
    fs::write(
        wallet.dir.join(".cookie"),
        format!("__cookie__:{}", "0".repeat(64)),
    )
    .unwrap();
    wallet
}

fn server(results: Vec<Value>) -> (String, std::thread::JoinHandle<()>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port().to_string();
    (port, replies(listener, results))
}
fn open(cx: &mut TestAppContext, wallet: &Wallet, index: usize) -> WindowHandle<Root> {
    let (window, _) = show(cx, reader(), Some(wallet.file()));
    frame(cx, window, |w, cx| w.click(("profile", index), cx));
    frame(cx, window, |w, cx| w.click("pay", cx));
    window
}
fn fill(
    cx: &mut TestAppContext,
    window: WindowHandle<Root>,
    port: &str,
    to: &str,
    value: &str,
    cap: &str,
) {
    frame(cx, window, |w, cx| {
        w.input("rent", cx);
        for (id, text) in [("port", port), ("cap", cap)] {
            w.click(id, cx);
            paste(w, cx, text);
        }
        w.click(("to", 0usize), cx);
        paste(w, cx, to);
        w.click(("amount", 0usize), cx);
        paste(w, cx, value);
    });
}
fn compare(
    cx: &mut TestAppContext,
    window: WindowHandle<Root>,
    wallet: &Wallet,
    cli: &Wallet,
    args: &[&str],
) {
    frame(cx, window, |w, cx| w.click("prepare", cx));
    frame(cx, window, |w, _| {
        assert!(
            w.try_find("warning").is_none(),
            "{:?}",
            w.find("warning").label()
        );
        assert_eq!(
            w.find("saved").label(),
            Some("Saved plan rent. Nothing was signed or sent.")
        );
    });
    cli.run(args);
    let query = match args[0] {
        "prepare" => "SELECT psbt FROM plans WHERE id='rent'",
        "evm-prepare" | "evm-token-prepare" => "SELECT raw FROM evm_plans WHERE id='rent'",
        "sol-prepare" => "SELECT message FROM sol_plans WHERE id='rent'",
        _ => unreachable!(),
    };
    let saved = |w: &Wallet| {
        let output=Command::new("python3").args(["-c","import sqlite3,sys;print(sqlite3.connect(sys.argv[1]).execute(sys.argv[2]).fetchone()[0])"]).arg(w.file()).arg(query).output().unwrap();
        assert!(
            output.status.success() && output.stdout.len() > 1,
            "{output:?}"
        );
        output.stdout
    };
    assert_eq!(saved(wallet), saved(cli));
}
fn refused(cx: &mut TestAppContext, window: WindowHandle<Root>, wallet: &Wallet, reason: &str) {
    frame(cx, window, |w, cx| w.click("prepare", cx));
    frame(cx, window, |w, _| {
        let warning = w.find("warning");
        assert!(
            warning.label().unwrap().contains(reason),
            "{:?}",
            warning.label()
        );
        assert_eq!(w.find("plan").value(), Some("rent"));
    });
    let out = Command::new(root().join("sigmoid-view"))
        .arg("--db")
        .arg(wallet.file())
        .args(["plan", "rent"])
        .output()
        .unwrap();
    assert_eq!(
        serde_json::from_slice::<Value>(&out.stdout).unwrap()["error"]["code"],
        "no_plan"
    );
}

#[gpui_kit::test]
fn solana_precision_network_and_funds(cx: &mut TestAppContext) {
    let genesis = json!("EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG");
    let success = vec![
        genesis.clone(),
        json!({"value":5000}),
        json!({"value":1030000000}),
        json!({"value":{"err":null}}),
        json!(540),
        json!({"value":true}),
    ];
    let (port, server) = server(
        [
            vec![
                json!("wrong"),
                genesis,
                json!({"value":5000}),
                json!({"value":1}),
            ],
            success.clone(),
            success,
        ]
        .concat(),
    );
    let wallet = Wallet::snapshots("");
    let window = open(cx, &wallet, 4);
    fill(cx, window, &port, SOL, "0.0010000001", "0.0000050001");
    frame(cx, window, |w, cx| {
        w.click("hash", cx);
        paste(w, cx, HASH);
    });
    refused(cx, window, &wallet, "fractional digits");
    frame(cx, window, |w, cx| {
        w.click(("amount", 0usize), cx);
        paste(w, cx, "0.001");
    });
    refused(
        cx,
        window,
        &wallet,
        "Maximum fee including rent: Enter a decimal amount with at most 9 fractional digits.",
    );
    frame(cx, window, |w, cx| {
        w.click("cap", cx);
        paste(w, cx, "0.000006");
    });
    refused(cx, window, &wallet, "Wrong Solana cluster");
    refused(cx, window, &wallet, "insufficient lamports");
    compare(
        cx,
        window,
        &wallet,
        &Wallet::snapshots(""),
        &[
            "sol-prepare",
            "Solana",
            &port,
            "rent",
            SOL,
            "1000000",
            "6000",
            HASH,
        ],
    );
    server.join().unwrap();
    frame(cx, window, |w, _| {
        assert_eq!(
            w.find("fee").label(),
            Some(
                "Maximum fee  0.000005 SOL  ·  5000 lamports\nFee cap  0.000006 SOL  ·  6000 lamports"
            )
        );
    });
    let identity = wallet.result("plan", "rent")["identity"].clone();
    let report = json!({"version":1,"plan":"rent","fee":{"max":"5000"},"status":"partial","reason":null,
        "point":{"kind":"slot","id":"503","height":"503"},"changes":[],
        "missing":[{"account":SOL,"asset":{"kind":"native","id":null,"decimals":9},"reason":"Balance not returned."}]});
    review::sql(
        &wallet,
        &format!(
            "CREATE TABLE previews(plan TEXT PRIMARY KEY,identity TEXT,at INTEGER,report TEXT);
             INSERT INTO previews VALUES('rent','{}',unixepoch(),'{report}')",
            identity.as_str().unwrap()
        ),
    );
    for (sql, expected) in [
        ("", "Balance age unknown"),
        (
            "ALTER TABLE sol_accounts ADD COLUMN slot TEXT; UPDATE sol_accounts SET slot='502'",
            "Stale balance. The simulation used a later slot. Refresh the balance.",
        ),
        (
            "UPDATE sol_accounts SET slot='503'",
            "at least as recent as the simulation",
        ),
    ] {
        review::sql(&wallet, sql);
        frame(cx, window, |w, cx| w.click("recheck", cx));
        frame(cx, window, |w, _| {
            let text = w.find("simulation").label().unwrap().to_owned();
            assert!(text.contains(expected), "{text}");
            assert!(!w.find("saved").label().unwrap().contains("Export blocked"));
        });
    }
}

#[gpui_kit::test]
fn ethereum_exact_amount(cx: &mut TestAppContext) {
    let success = vec![
        json!("0xaa36a7"),
        json!({"hash":format!("0x{:064x}",12)}),
        json!("0x20000000000000000"),
        json!("0x"),
        json!("0x5208"),
        json!("0x"),
        json!({"hash":format!("0x{:064x}",100)}),
        json!("0x7"),
    ];
    let (port, server) = server([success.clone(), success].concat());
    let wallet = Wallet::snapshots("");
    let window = open(cx, &wallet, 1);
    fill(
        cx,
        window,
        &port,
        TO,
        "1.000000000000000001",
        "0.0000000000010000001",
    );
    frame(cx, window, |w, cx| {
        w.click("priority", cx);
        paste(w, cx, "0.0000000021");
        w.click("rate", cx);
        paste(w, cx, "0.00000002");
    });
    refused(
        cx,
        window,
        &wallet,
        "Priority: Enter a decimal amount with at most 9 fractional digits.",
    );
    frame(cx, window, |w, cx| {
        w.click("priority", cx);
        paste(w, cx, "0.000000002");
    });
    refused(
        cx,
        window,
        &wallet,
        "Maximum total fee: Enter a decimal amount with at most 18 fractional digits.",
    );
    frame(cx, window, |w, cx| {
        w.click("cap", cx);
        paste(w, cx, "0.000000000001");
    });
    compare(
        cx,
        window,
        &wallet,
        &Wallet::snapshots(""),
        &[
            "evm-prepare",
            "Ethereum",
            &port,
            "rent",
            TO,
            "0xde0b6b3a7640001",
            "0x2",
            "0x14",
            "0xf4240",
        ],
    );
    server.join().unwrap();
    frame(cx, window, |w, _| {
        assert_eq!(
            w.find("fee").label(),
            Some(
                "Maximum fee  0.00000000000042 ETH  ·  420000 wei\nFee cap  0.000000000001 ETH  ·  1000000 wei"
            )
        );
    });
}

#[gpui_kit::test]
fn token_uses_the_saved_precision(cx: &mut TestAppContext) {
    let sql = "DELETE FROM erc20 WHERE scale='-'; UPDATE erc20 SET scale='6',block=printf('0x%064x',100);";
    let success = vec![
        json!("0xaa36a7"),
        json!({"hash":format!("0x{:064x}",12)}),
        json!("0x20000000000000000"),
        json!(format!("0x{:064x}", 6)),
        json!(format!("0x{:064x}", 1230000)),
        json!("0x186a0"),
        json!("0x7"),
        json!(format!("0x{:064x}", 1)),
        json!({"hash":format!("0x{:064x}",100)}),
    ];
    let (port, server) = server([success.clone(), success].concat());
    let wallet = Wallet::snapshots(sql);
    let (window, _) = show(cx, reader(), Some(wallet.file()));
    frame(cx, window, |w, cx| w.click(("profile", 1usize), cx));
    frame(cx, window, |w, cx| w.click(("pay-token", 0usize), cx));
    fill(cx, window, &port, TO, "1.23", "0.000000000003");
    frame(cx, window, |w, cx| {
        w.click("priority", cx);
        paste(w, cx, "0.000000002");
        w.click("rate", cx);
        paste(w, cx, "0.00000002");
    });
    compare(
        cx,
        window,
        &wallet,
        &Wallet::snapshots(sql),
        &[
            "evm-token-prepare",
            "Ethereum",
            &port,
            "rent",
            "coin",
            TO,
            "0x12c4b0",
            "0x2",
            "0x14",
            "0x2dc6c0",
        ],
    );
    server.join().unwrap();
    review::sql(
        &wallet,
        "INSERT INTO erc20 SELECT name,id,domain,genesis,'0xabababababababababababababababababababab','2',units,block FROM erc20",
    );
    frame(cx, window, |w, cx| w.click("recheck", cx));
    frame(cx, window, |w, _| {
        let row = w.find(("output", 0usize));
        let text = row.label().unwrap();
        assert!(text.contains("1.23 coin  ·  1230000 base units"));
        assert!(text.contains("0xcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd"));
        assert!(!text.contains("0xabab"));
    });
}

#[gpui_kit::test]
fn bitcoin_freeze_selection_and_change(cx: &mut TestAppContext) {
    let tip = format!("{:064x}", 123);
    let success = vec![
        json!({"chain":"regtest"}),
        json!("0f9188f13cb7b2c71f2a335e3a4fc328bf5beb436012afca590b1a11466e2206"),
        json!({"mempoolminfee":0,"minrelaytxfee":0}),
        json!(tip),
        json!({"bestblock":tip}),
    ];
    let (port, server) = server([success[..4].to_vec(), success.clone(), success].concat());
    let wallet = bitcoin();
    let window = open(cx, &wallet, 0);
    fill(cx, window, &port, FIRST, "0.001", "1000");
    frame(cx, window, |w, cx| {
        w.click("rate", cx);
        paste(w, cx, "2");
        w.click("cookie", cx);
    });
    cx.simulate_path_prompt_response(|_| Some(vec![wallet.dir.join(".cookie")]));
    frame(cx, window, |w, cx| w.click(("freeze", 0usize), cx));
    frame(cx, window, |w, cx| {
        assert_eq!(w.find(("choose", 0usize)).disabled(), Some(true));
        assert_eq!(w.find(("freeze", 0usize)).label(), Some("Unfreeze"));
        w.click(("freeze", 0usize), cx);
    });
    frame(cx, window, |w, cx| w.click(("choose", 0usize), cx));
    let point = format!("{TX}:0");
    wallet.run(&["freeze", "Bitcoin", &point]);
    refused(cx, window, &wallet, "frozen");
    wallet.run(&["unfreeze", "Bitcoin", &point]);
    let cli = bitcoin();
    compare(
        cx,
        window,
        &wallet,
        &cli,
        &[
            "prepare",
            "Bitcoin",
            "--network",
            "regtest",
            "--port",
            &port,
            "--cookie",
            cli.dir.join(".cookie").to_str().unwrap(),
            "rent",
            "--rate",
            "2",
            "1000",
            "--only",
            &point,
            FIRST,
            "0.001",
        ],
    );
    server.join().unwrap();
    frame(cx, window, |w, _| {
        assert!(w.find(("output", 0usize)).label().unwrap().contains(FIRST));
        assert!(
            w.find(("output", 1usize))
                .label()
                .unwrap()
                .starts_with("Change")
        );
        assert!(w.find("fee").label().unwrap().contains("1000 sat"));
    });
    review::sql(&wallet, "UPDATE plans SET cap='1'");
    frame(cx, window, |w, cx| w.click("recheck", cx));
    frame(cx, window, |w, _| {
        assert!(w.find("saved").label().unwrap().contains("Export blocked"));
        assert!(
            w.find(("check", 2usize))
                .label()
                .unwrap()
                .contains("Failed: Fee")
        );
    });
}

#[gpui_kit::test]
fn pasted_key_and_late_coin_list(cx: &mut TestAppContext) {
    let wallet = Wallet::snapshots("");
    let (window, _) = show(cx, reader(), Some(wallet.file()));
    frame(cx, window, |w, cx| {
        w.click("pay", cx);
        w.click(("profile", 1usize), cx);
    });
    frame(cx, window, |w, cx| {
        w.click("pay", cx);
        w.click(("to", 0usize), cx);
        paste(w, cx, &format!("0x{}", "ab".repeat(32)));
        assert_eq!(w.find("warning").label(), Some(WARNING));
        assert_eq!(w.find(("to", 0usize)).value(), Some(""));
        assert!(w.try_find(("choose", 0usize)).is_none());
    });
}

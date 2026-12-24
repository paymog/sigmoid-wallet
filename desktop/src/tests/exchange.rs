use super::*;
use std::os::unix::fs::PermissionsExt;

const COMPLETE: &str = "Signatures match this plan. Nothing was sent.";

pub(super) fn recorded(wallet: &Wallet) -> Backend {
    // Ubuntu's system OpenSSL lacks KECCAK-256. The helper starts with an empty environment.
    if let Some(lib) = std::env::var_os("BEND_LIBCRYPTO") {
        std::os::unix::fs::symlink(lib, wallet.dir.join("libcrypto.so.3")).unwrap();
    }
    for helper in ["sigmoid-wallet", "sigmoid-view"] {
        let script = wallet.dir.join("source");
        fs::write(
            &script,
            format!(
                r#"#!/bin/sh
case "$3" in
    validate-return) [ "$#" = 8 ] || {{ [ "$#" = 9 ] && [ "$9" = --retry ]; }} || exit 2 ;;
    cosigners) [ "$#" = 8 ] || exit 2 ;;
    combine|export-device) [ "$#" = 4 ] || exit 2 ;;
esac
echo "$3" >> "${{0%/*}}/commands"
if [ -f "${{0%/*}}/libcrypto.so.3" ]; then export BEND_LIBCRYPTO="${{0%/*}}/libcrypto.so.3"; fi
exec "{}/{helper}" "$@"
"#,
                root().display()
            ),
        )
        .unwrap();
        fs::set_permissions(&script, fs::Permissions::from_mode(0o700)).unwrap();
        install(&script, &wallet.dir.join(helper));
    }
    Backend::in_dir(&wallet.dir).unwrap()
}

pub(super) fn import(
    cx: &mut TestAppContext,
    window: WindowHandle<Root>,
    wallet: &Wallet,
    files: &[&str],
    multi: bool,
) {
    frame(cx, window, |w, cx| w.click("import", cx));
    cx.run_until_parked();
    cx.simulate_path_prompt_response(|prompt| {
        assert_eq!(prompt.multiple, multi);
        Some(files.iter().map(|name| wallet.dir.join(name)).collect())
    });
    frame(cx, window, |w, _| assert!(w.find("saved").visible()));
}

pub(super) fn save(
    cx: &mut TestAppContext,
    window: WindowHandle<Root>,
    button: &'static str,
    path: PathBuf,
) {
    frame(cx, window, |w, cx| w.click(button, cx));
    cx.run_until_parked();
    assert!(cx.did_prompt_for_new_path());
    cx.simulate_new_path_selection(|_| Some(path));
    cx.run_until_parked();
}

pub(super) fn text(
    cx: &mut TestAppContext,
    window: WindowHandle<Root>,
    id: &'static str,
) -> String {
    let mut result = String::new();
    frame(cx, window, |w, _| {
        result = w.find(id).label().unwrap().to_owned()
    });
    result
}

pub(super) fn open(cx: &mut TestAppContext, window: WindowHandle<Root>, index: usize) {
    frame(cx, window, |w, cx| w.click(("profile", index), cx));
    frame(cx, window, |w, cx| w.click("plans", cx));
    frame(cx, window, |w, cx| w.click(("review", 0usize), cx));
}

#[gpui_kit::test]
fn exchange_refusals(cx: &mut TestAppContext) {
    let wallet=Wallet::snapshots("CREATE TABLE evm_plans(id TEXT PRIMARY KEY,name TEXT,sender TEXT,raw TEXT,state TEXT);
        INSERT INTO evm_plans SELECT 'rent',name,lower(address),'0x02ea83aa36a7070214825208941111111111111111111111111111111111111111880de0b6b3a764000180c0','prepared' FROM profiles WHERE name='Ethereum';");
    let (window, _) = show(cx, Ok(recorded(&wallet)), Some(wallet.file()));
    open(cx, window, 1);
    let path = wallet.dir.join("payment.txt");
    save(cx, window, "export", path.clone());
    let expected = format!(
        "{}\n",
        wallet.result("plan", "rent")["payload"].as_str().unwrap()
    );
    assert_eq!(fs::read_to_string(&path).unwrap(), expected);
    let log = wallet.dir.join("commands");
    let before = fs::read(&log).unwrap();
    for (file, value, reason) in [
        ("words", PHRASE.to_owned(), "secret"),
        ("key", "f".repeat(64), "secret"),
        ("large", "a".repeat((1 << 20) + 1), "exceeds"),
    ] {
        fs::write(wallet.dir.join(file), value).unwrap();
        import(cx, window, &wallet, &[file], false);
        let error = text(cx, window, "exchange-error");
        assert!(error.contains(file) && error.contains(reason), "{error}");
        assert_eq!(fs::read(&log).unwrap(), before);
    }
    import(cx, window, &wallet, &["payment.txt"], false);
    assert!(
        fs::read_to_string(&log)
            .unwrap()
            .ends_with("validate-return\n")
    );
    review::sql(
        &wallet,
        "UPDATE evm_plans SET raw=replace(raw,'000180c0','000280c0')",
    );
    import(cx, window, &wallet, &["payment.txt"], false);
    assert!(text(cx, window, "exchange-error").contains("plan changed"));
    frame(cx, window, |w, cx| w.click("export", cx));
    assert!(text(cx, window, "exchange-error").contains("plan changed"));
    assert!(!cx.did_prompt_for_new_path());
    assert_eq!(fs::read_to_string(path).unwrap(), expected);
}

pub(super) fn offline(wallet: &Wallet, name: Option<&str>) {
    assert!(
        Command::new("python3")
            .current_dir(root())
            .args(["-m", "desktop.src.tests.exchange"])
            .arg(&wallet.dir)
            .args(name)
            .status()
            .unwrap()
            .success()
    );
}

#[gpui_kit::test]
#[ignore = "requires the offline signer and requirements-test.txt"]
fn exchange_with_offline_signer(cx: &mut TestAppContext) {
    let wallet = Wallet::new();
    offline(&wallet, None);
    fs::rename(wallet.dir.join("public.db"), wallet.file()).unwrap();
    let before = fs::read(wallet.file()).unwrap();
    let (window, _) = show(cx, Ok(recorded(&wallet)), Some(wallet.file()));
    for (index, name) in ["bitcoin", "core", "eth", "multi", "sol"]
        .into_iter()
        .enumerate()
    {
        open(cx, window, index);
        save(cx, window, "export", wallet.dir.join(name));
        assert!(text(cx, window, "instructions").contains("CODE"));
        offline(&wallet, Some(name));
        let signed = format!("{name}.signed");
        if name == "eth" {
            for file in ["another-plan", "another-key", "another-network", "eth"] {
                import(cx, window, &wallet, &[file], false);
                let error = text(cx, window, "exchange-error");
                assert!(
                    error.contains(file)
                        && error.contains(if file == "eth" { "unsigned" } else { "plan" }),
                    "{error}"
                );
                assert!(!text(cx, window, "saved").contains(COMPLETE));
            }
        }
        if name == "bitcoin" {
            import(cx, window, &wallet, &["tampered.psbt"], false);
            assert!(text(cx, window, "exchange-error").contains("invalid"));
            import(cx, window, &wallet, &["device.psbt"], false);
            assert!(text(cx, window, "saved").contains(COMPLETE));
        }
        if name == "multi" {
            import(cx, window, &wallet, &["tampered.psbt", &signed], true);
            assert!(text(cx, window, "exchange-error").contains("tampered.psbt"));
            let first = text(cx, window, "cosigners");
            assert!(
                first.contains("2 of 3") && first.contains("73c5da0a  ·  Signed every input"),
                "{first}"
            );
            assert_eq!(first.matches("Outstanding").count(), 2);
            assert!(first.contains("8dfc9b34 m/48'/1'/0'/2'  ·  Outstanding"));
            assert!(first.contains("8dfc9b34 m/48'/1'/1'/2'  ·  Outstanding"));
            import(cx, window, &wallet, &[&signed], true);
            assert_eq!(text(cx, window, "cosigners"), first);
            frame(cx, window, |w, cx| w.click("recheck", cx));
            fs::write(wallet.dir.join("too-much.psbt"), "Z".repeat(1 << 20)).unwrap();
            import(
                cx,
                window,
                &wallet,
                &[&signed, "too-much.psbt", "device.psbt"],
                true,
            );
            let refused = text(cx, window, "exchange-error");
            assert!(
                refused.contains("too-much.psbt") && refused.contains("1 MiB"),
                "{refused}"
            );
            let rows = text(cx, window, "cosigners");
            assert!(
                rows.contains("8dfc9b34 m/48'/1'/1'/2'  ·  Not needed"),
                "{rows}"
            );
            assert!(!rows.contains("Outstanding"));
            assert_eq!(
                text(cx, window, "cosigners")
                    .matches("Signed every input")
                    .count(),
                2
            );
            let combined = wallet.dir.join("combined.psbt");
            save(cx, window, "save-combined", combined.clone());
            assert!(fs::read(combined).unwrap().ends_with(b"\n"));
            frame(cx, window, |w, cx| w.click("recheck", cx));
            import(cx, window, &wallet, &["device.psbt"], true);
            assert_eq!(
                text(cx, window, "cosigners").matches("Outstanding").count(),
                2
            );
            import(cx, window, &wallet, &["combined.psbt"], true);
        } else {
            import(cx, window, &wallet, &[&signed], false);
        }
        assert!(text(cx, window, "saved").contains(COMPLETE), "{name}");
        frame(cx, window, |w, cx| w.click("back", cx));
        assert_eq!(fs::read(wallet.file()).unwrap(), before);
    }
    open(cx, window, 0);
    review::sql(
        &wallet,
        "UPDATE descriptors SET receive='invalid' WHERE name='bitcoin'",
    );
    frame(cx, window, |w, cx| w.click("export", cx));
    assert!(text(cx, window, "exchange-error").contains("device checks failed"));
    assert!(!cx.did_prompt_for_new_path());
    let log = fs::read_to_string(wallet.dir.join("commands")).unwrap();
    for cmd in log.lines() {
        assert!(
            matches!(
                cmd,
                "list"
                    | "tokens"
                    | "payments"
                    | "outcome"
                    | "review"
                    | "preview"
                    | "plan"
                    | "balance"
                    | "history"
                    | "evm-show"
                    | "hyper-show"
                    | "sol-show"
                    | "export-device"
                    | "validate-return"
                    | "cosigners"
                    | "combine"
            ),
            "{cmd}"
        );
    }
    assert!(log.contains("combine") && log.contains("validate-return"));
}

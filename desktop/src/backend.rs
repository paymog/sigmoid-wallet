//! The only process boundary of the app. Both programs are bundled.

use std::{
    fmt,
    io::{Read, Write as _},
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
        mpsc,
    },
    thread,
    time::{Duration, Instant},
};

use serde::{Deserialize, de::DeserializeOwned};

mod allowance;
pub use allowance::*;
mod payment;
pub use payment::*;
mod review;
pub use review::*;
mod snapshot;
pub use snapshot::*;

const READER: &str = "sigmoid-view";
const WALLET: &str = "sigmoid-wallet";
pub const WARNING: &str =
    "Field cleared. Never enter a recovery phrase or private key. Use public data only.";

pub fn secret(value: &str) -> bool {
    if value.split_whitespace().nth(11).is_some() {
        return true;
    }
    if value
        .split(|c: char| !c.is_ascii_hexdigit())
        .any(|s| s.len() >= 64)
    {
        return true;
    }
    value.split(|c: char| !c.is_ascii_alphanumeric()).any(|s| {
        // Public keys can contain these letters later by chance.
        if s.get(1..4).is_some_and(|p| p.eq_ignore_ascii_case("prv")) {
            return true;
        }
        let length = match s.as_bytes().first() {
            Some(b'5' | b'9') => 51,
            Some(b'K' | b'L' | b'c') => 52,
            _ => return false,
        };
        s.get(..length)
            .is_some_and(|key| !key.contains(['0', 'O', 'I', 'l']))
    })
}

pub enum Import {
    Plain,
    Hardware(String),
    Multisig,
}

pub struct Receive {
    pub name: String,
    pub network: String,
    pub port: String,
    pub cookie: PathBuf,
}

pub struct Reservation {
    pub address: String,
    pub warning: Option<String>,
}

#[derive(Deserialize)]
pub struct ReservedAddress {
    pub index: String,
    pub address: Option<String>,
}

fn reserved_address(stdout: &[u8], network: &str) -> Option<String> {
    let address = std::str::from_utf8(stdout).ok()?.strip_suffix('\n')?;
    valid_address(address, network).map(str::to_owned)
}

fn valid_address<'a>(address: &'a str, network: &str) -> Option<&'a str> {
    let prefix = match network {
        "mainnet" => "bc",
        "signet" => "tb",
        "regtest" => "bcrt",
        _ => return None,
    };
    let (hrp, version, program) = bech32::segwit::decode(address).ok()?;
    (hrp.as_str() == prefix && matches!((version.to_u8(), program.len()), (0, 20 | 32) | (1, 32)))
        .then_some(address)
}

#[test]
fn accepts_only_one_bitcoin_address_on_the_requested_network() {
    let address = "bcrt1q022amqf3jv7mg744rcjmst222dfazqvmurt943";
    let line = format!("{address}\n");
    assert_eq!(
        reserved_address(line.as_bytes(), "regtest").as_deref(),
        Some(address)
    );
    for network in ["signet", "mainnet", "unknown"] {
        assert_eq!(reserved_address(line.as_bytes(), network), None);
    }
    for bad in [
        address.to_owned(),
        format!("{line}{line}"),
        format!("{line}\n"),
        line.replace('3', "4"),
        format!(" {line}"),
    ] {
        assert_eq!(reserved_address(bad.as_bytes(), "regtest"), None);
    }
}

pub enum Write {
    Create {
        name: String,
        chain: String,
        network: String,
        address: String,
        path: String,
    },
    Select(Profile),
    Bitcoin {
        name: String,
        network: String,
        port: String,
        cookie: PathBuf,
        receive: String,
        change: String,
        kind: Import,
    },
}
const VERSION: u64 = 1;
const LIMIT: u64 = 64 << 20;
const TIMEOUT: Duration = Duration::from_secs(10);

/// Read requests use the versioned JSON contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Query {
    Profiles,
    Addresses,
    Balance,
    History,
    Utxos,
    Plan,
    Payments,
    Outcome,
    Review,
    Preview,
    Evm,
    Sol,
    Hyper,
    Tokens,
    Allowances,
}

impl Query {
    fn command(self) -> &'static str {
        match self {
            Query::Profiles => "list",
            Query::Addresses => "addresses",
            Query::Balance => "balance",
            Query::History => "history",
            Query::Utxos => "utxos",
            Query::Plan => "plan",
            Query::Payments => "payments",
            Query::Outcome => "outcome",
            Query::Review => "review",
            Query::Preview => "preview",
            Query::Evm => "evm-show",
            Query::Sol => "sol-show",
            Query::Hyper => "hyper-show",
            Query::Tokens => "tokens",
            Query::Allowances => "evm-allowances",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct Profile {
    pub name: String,
    pub chain: String,
    pub network: String,
    pub address: String,
    pub path: String,
    pub selected: bool,
    pub asset: String,
}

#[derive(Deserialize)]
struct Profiles {
    profiles: Vec<Profile>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// The reader next to the app is missing or is not a regular file.
    Reader(String),
    /// The wallet file cannot be used.
    File(String),
    Write(String),
    /// The reader broke the version 1 contract, so its output is not shown.
    Contract(String),
    /// The reader refused the request.
    Refused {
        code: String,
        message: String,
    },
}

impl Error {
    pub fn title(&self) -> &'static str {
        match self {
            Error::Reader(_) => "Wallet reader unavailable",
            Error::File(_) => "Cannot open this file",
            Error::Write(_) => "Cannot update this wallet",
            Error::Contract(_) => "Unexpected reply from the wallet reader",
            Error::Refused { .. } => "Cannot read this wallet",
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Reader(text)
            | Error::File(text)
            | Error::Write(text)
            | Error::Contract(text) => f.write_str(text),
            Error::Refused { code, message } => write!(f, "{message} ({code})"),
        }
    }
}

#[derive(Deserialize)]
struct Envelope<T> {
    #[serde(flatten)]
    extra: std::collections::BTreeMap<String, serde::de::IgnoredAny>,
    version: u64,
    ok: bool,
    command: String,
    result: Option<T>,
    error: Option<Fault>,
}

#[derive(Deserialize)]
struct Fault {
    code: String,
    message: String,
}

#[derive(Clone, Debug)]
pub struct Backend {
    reader: PathBuf,
    wallet: PathBuf,
    timeout: Duration,
}

impl Backend {
    /// Uses the reader in the app's own directory, never `PATH` or a setting.
    pub fn bundled() -> Result<Self, Error> {
        let exe = std::env::current_exe()
            .and_then(|path| path.canonicalize())
            .map_err(|e| Error::Reader(e.to_string()))?;
        Self::in_dir(exe.parent().unwrap_or(Path::new("/")))
    }

    pub fn in_dir(dir: &Path) -> Result<Self, Error> {
        let program = |name: &str| {
            let path = dir.join(name);
            match path.symlink_metadata() {
                Ok(meta) if meta.is_file() => Ok(path),
                Ok(_) => Err(Error::Reader(format!(
                    "{} is not a regular file",
                    path.display()
                ))),
                Err(e) => Err(Error::Reader(format!("{}: {e}", path.display()))),
            }
        };
        Ok(Self {
            reader: program(READER)?,
            wallet: program(WALLET)?,
            timeout: TIMEOUT,
        })
    }

    pub fn profiles(&self, db: &Path) -> Result<Vec<Profile>, Error> {
        self.query::<Profiles>(db, Query::Profiles, None)
            .map(|mut r| {
                r.profiles.retain(Profile::can_sync);
                r.profiles
            })
    }

    pub fn addresses(&self, db: &Path, profile: &Profile) -> Result<Vec<ReservedAddress>, Error> {
        #[derive(Deserialize)]
        struct Reply {
            addresses: Vec<ReservedAddress>,
        }
        let reply: Reply = self.query(db, Query::Addresses, Some(&profile.name))?;
        for row in &reply.addresses {
            if row.index.parse::<u32>().is_err()
                || row
                    .address
                    .as_deref()
                    .is_some_and(|a| valid_address(a, &profile.network).is_none())
            {
                return Err(Error::Contract("Invalid Bitcoin receive address.".into()));
            }
        }
        Ok(reply.addresses)
    }

    pub fn receive(&self, db: &Path, request: Receive) -> Result<Reservation, Error> {
        let mut command = Command::new(&self.wallet);
        command
            .arg("--db")
            .arg(database(db)?)
            .args([
                "receive",
                &request.name,
                "--network",
                &request.network,
                "--port",
                &request.port,
                "--cookie",
            ])
            .arg(request.cookie);
        let lost = || {
            Error::Write("No valid address came back. The wallet may have skipped an address. This is harmless.".into())
        };
        let output = run(command, Wait::Deadline(self.timeout)).map_err(|e| match e {
            Error::Write(_) => e,
            _ => lost(),
        })?;
        if !output.status.success() {
            return Err(
                if output.stderr.is_empty() || output.status.code().is_none() {
                    lost()
                } else {
                    write_error(&output.stderr)
                },
            );
        }
        Ok(Reservation {
            address: reserved_address(&output.stdout, &request.network).ok_or_else(lost)?,
            warning: (!output.stderr.is_empty()).then(|| {
                first_message(&output.stderr)
                    .replace("Run discover first", "Sync this account first")
            }),
        })
    }

    pub fn write(&self, db: &Path, request: Write) -> Result<String, Error> {
        let mut command = Command::new(&self.wallet);
        command.arg("--db").arg(database(db)?);
        let mut timeout = self.timeout;
        let (name, expected) = match request {
            Write::Create {
                name,
                chain,
                network,
                address,
                path,
            } => {
                command.args([
                    "create",
                    &name,
                    &chain,
                    "--network",
                    &network,
                    &address,
                    "--path",
                    &path,
                ]);
                (name, format!("v1:{chain}:{network}:{address}:{path}\n"))
            }
            Write::Select(p) => {
                command.args(["select", &p.name, &p.chain, "--network", &p.network]);
                (p.name, format!("{}\n", p.address))
            }
            Write::Bitcoin {
                name,
                network,
                port,
                cookie,
                receive,
                change,
                kind,
            } => {
                timeout = Duration::from_secs(60);
                let action = match kind {
                    Import::Plain => "import-btc",
                    Import::Hardware(_) => "import-hardware",
                    Import::Multisig => "import-multisig",
                };
                command
                    .args([
                        action,
                        &name,
                        "--network",
                        &network,
                        "--port",
                        &port,
                        "--cookie",
                    ])
                    .arg(cookie)
                    .args([receive, change]);
                if let Import::Hardware(address) = kind {
                    command.arg(address);
                }
                (
                    name,
                    "Imported Bitcoin receive and change descriptors\n".into(),
                )
            }
        };
        let output = run(command, Wait::Deadline(timeout)).map_err(|e| match e {
            Error::Reader(text) => Error::Write(format!("{text}. Reload to check the account.")),
            e => e,
        })?;
        if output.status.success() && output.stdout == expected.as_bytes() {
            return Ok(name);
        }
        Err(write_error(&output.stderr))
    }

    fn query<T: DeserializeOwned>(
        &self,
        db: &Path,
        query: Query,
        name: Option<&str>,
    ) -> Result<T, Error> {
        let mut command = Command::new(&self.reader);
        command
            .arg("--db")
            .arg(database(db)?)
            .arg(query.command())
            .args(name);
        let output = run(command, Wait::Deadline(self.timeout))?;
        decode(output.status.success(), &output.stdout, query.command())
    }
}

fn first_message(stderr: &[u8]) -> String {
    String::from_utf8_lossy(stderr)
        .lines()
        .next()
        .unwrap_or_default()
        .chars()
        .filter(|c| !c.is_control())
        .take(200)
        .collect()
}

fn write_error(stderr: &[u8]) -> Error {
    let message = first_message(stderr);
    Error::Write(match message.as_str() {
        "UNIQUE constraint failed: profiles.name" => {
            "That account name is already in use. Choose another name.".into()
        }
        "Bitcoin Core transport failed" => {
            "Cannot reach Bitcoin Core. Check that it is running, and check the port.".into()
        }
        "" => "Unexpected wallet reply. Reload to check the account.".into(),
        _ => message,
    })
}

fn database(db: &Path) -> Result<PathBuf, Error> {
    // An absolute path cannot be read as an option.
    let db = db
        .canonicalize()
        .map_err(|e| Error::File(format!("{}: {e}", db.display())))?;
    if !db.is_file() {
        return Err(Error::File(format!("{} is not a file", db.display())));
    }
    Ok(db)
}

fn decode<T: DeserializeOwned>(success: bool, output: &[u8], command: &str) -> Result<T, Error> {
    let reply: Envelope<T> =
        serde_json::from_slice(output).map_err(|e| Error::Contract(e.to_string()))?;
    if reply.version != VERSION {
        return Err(Error::Contract(format!(
            "Unsupported version {}",
            reply.version
        )));
    }
    if reply.command != command
        || reply.ok != success
        || (!reply.extra.is_empty()
            && matches!(
                command,
                "evm-allowances" | "evm-approve" | "review" | "outcome" | "payments"
            ))
    {
        return Err(Error::Contract(
            "The reply does not match the request".into(),
        ));
    }
    match (reply.ok, reply.result, reply.error) {
        (true, Some(result), None) => Ok(result),
        (false, None, Some(Fault { code, message })) => Err(Error::Refused { code, message }),
        _ => Err(Error::Contract("The reply has no single result".into())),
    }
}

enum Wait<'a> {
    Signed(Arc<str>),
    Deadline(Duration),
    Outpoints(Duration, usize),
    Sync {
        cancel: &'a AtomicBool,
        pin: Option<usize>,
    },
}

fn run(mut command: Command, wait: Wait) -> Result<Output, Error> {
    let (deadline, cancel, pin) = match &wait {
        Wait::Signed(input) => {
            if input.len() > review::MAX_SIGNED {
                return Err(Error::Write("The signed files exceed 1 MiB.".into()));
            }
            let timeout = if command
                .get_args()
                .nth(2)
                .is_some_and(|c| c == "submit-plan")
            {
                Duration::from_secs(180)
            } else {
                TIMEOUT
            };
            (Some(Instant::now() + timeout), None, None)
        }
        Wait::Deadline(timeout) | Wait::Outpoints(timeout, _) => {
            (Some(Instant::now() + *timeout), None, None)
        }
        Wait::Sync { cancel, pin } => (None, Some(*cancel), *pin),
    };
    if command.get_args().enumerate().any(|(i, arg)| {
        let arg = arg.to_string_lossy();
        if matches!(wait, Wait::Outpoints(_, index) if index == i) {
            !arg.split(',').all(payment::outpoint)
        } else if matches!(wait, Wait::Signed(_)) && i == 5 {
            // Only the reviewed plan identity can occupy this position.
            arg.len() != 64 || !arg.bytes().all(|b| b.is_ascii_hexdigit())
        } else if Some(i) == pin {
            !trusted_block(&arg)
        } else {
            secret(&arg)
        }
    }) {
        return Err(Error::Write(WARNING.into()));
    }
    let failed = |e: std::io::Error| Error::Reader(e.to_string());
    let remaining = || {
        if cancel.is_some_and(|c| c.load(Ordering::Relaxed)) {
            return Err(Error::Write(
                "Sync cancelled. Reload to check the saved data.".into(),
            ));
        }
        match deadline {
            None => Ok(Duration::from_millis(50)),
            Some(end) => end
                .checked_duration_since(Instant::now())
                .ok_or_else(|| Error::Reader("The wallet did not answer in time".into())),
        }
    };
    remaining()?;
    let mut child = command
        .env_clear()
        .current_dir("/")
        .stdin(if matches!(wait, Wait::Signed(_)) {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(failed)?;
    fn pipe(
        stream: impl Read + Send + 'static,
        remaining: &impl Fn() -> Result<Duration, Error>,
    ) -> impl FnOnce() -> Result<Vec<u8>, Error> {
        let (send, output) = mpsc::channel();
        thread::spawn(move || {
            let mut bytes = Vec::new();
            let read = stream
                .take(LIMIT + 1)
                .read_to_end(&mut bytes)
                .map(|_| bytes);
            let _ = send.send(read);
        });
        move || {
            let bytes = loop {
                match output.recv_timeout(remaining()?) {
                    Ok(read) => break read.map_err(|e| Error::Reader(e.to_string()))?,
                    Err(mpsc::RecvTimeoutError::Timeout) => continue,
                    Err(_) => return Err(Error::Reader("Cannot read wallet output".into())),
                }
            };
            if bytes.len() as u64 > LIMIT {
                return Err(Error::Contract("The reply is too large".into()));
            }
            Ok(bytes)
        }
    }
    let writer = if let Wait::Signed(input) = wait {
        let mut stdin = child.stdin.take().unwrap();
        let (send, receive) = mpsc::channel();
        thread::spawn(move || {
            let _ = send.send(stdin.write_all(input.as_bytes()));
        });
        Some(receive)
    } else {
        None
    };
    let stdout = pipe(child.stdout.take().unwrap(), &remaining);
    let stderr = pipe(child.stderr.take().unwrap(), &remaining);
    let finish = || {
        let stdout = stdout()?;
        let stderr = stderr()?;
        loop {
            match child.try_wait().map_err(failed)? {
                Some(status) => {
                    if let Some(writer) = writer
                        && status.success()
                    {
                        writer
                            .recv_timeout(remaining()?)
                            .map_err(|_| {
                                Error::Write("Cannot give the file to the wallet.".into())
                            })?
                            .map_err(failed)?;
                    }
                    return Ok(Output {
                        status,
                        stdout,
                        stderr,
                    });
                }
                None => {
                    remaining()?;
                    thread::sleep(Duration::from_millis(1));
                }
            }
        }
    };
    let result = { finish }();
    if result.is_err() {
        let _ = child.kill();
        let _ = child.wait();
    }
    result
}

#[cfg(test)]
mod tests {
    use std::{
        fs,
        os::unix::fs::PermissionsExt,
        sync::atomic::{AtomicU32, Ordering},
    };

    use super::*;

    struct Fake {
        dir: PathBuf,
    }

    impl Fake {
        fn new(script: &str) -> Self {
            static NEXT: AtomicU32 = AtomicU32::new(0);
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let dir =
                std::env::temp_dir().join(format!("sigmoid-desktop-{}-{id}", std::process::id()));
            fs::create_dir(&dir).unwrap();
            let dir = dir.canonicalize().unwrap();
            fs::write(dir.join("-wallet.db"), "").unwrap();
            let source = dir.join("source");
            fs::write(&source, format!("#!/bin/sh\n{script}\n")).unwrap();
            fs::set_permissions(&source, fs::Permissions::from_mode(0o700)).unwrap();
            crate::tests::install(&source, &dir.join(READER));
            fs::hard_link(dir.join(READER), dir.join(WALLET)).unwrap();
            Self { dir }
        }

        fn profiles(&self) -> Result<Vec<Profile>, Error> {
            Backend::in_dir(&self.dir)
                .unwrap()
                .profiles(&self.dir.join("-wallet.db"))
        }
    }

    impl Drop for Fake {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.dir);
        }
    }

    const EMPTY: &str = r#"{"version":1,"ok":true,"command":"list","result":{"profiles":[]}}"#;

    #[test]
    fn lost_reservation_explains_the_skipped_address() {
        let fake = Fake::new("exit 0");
        let result = Backend::in_dir(&fake.dir).unwrap().receive(
            &fake.dir.join("-wallet.db"),
            Receive {
                name: "savings".into(),
                network: "regtest".into(),
                port: "18443".into(),
                cookie: ".cookie".into(),
            },
        );
        assert!(
            matches!(result, Err(Error::Write(text)) if text.contains("skipped an address") && text.contains("harmless"))
        );
    }

    fn reply(json: &str) -> Result<Vec<Profile>, Error> {
        Fake::new(&format!("printf '%s\\n' '{json}'")).profiles()
    }

    #[test]
    fn base_profiles_offer_evm_payments() {
        let json = r#"{"version":1,"ok":true,"command":"list","result":{"profiles":[
            {"name":"base","chain":"base","network":"mainnet","address":"a","path":"p","selected":true,"asset":"base:8453:native"},
            {"name":"eth","chain":"eth","network":"mainnet","address":"a","path":"p","selected":false,"asset":"evm:1:native"}]}}"#;
        let profiles = reply(json).unwrap();
        let base = profiles.iter().find(|p| p.name == "base").unwrap();
        for kind in [Kind::Native, Kind::Erc20, Kind::Revoke] {
            assert!(kind.supported(base, Family::Evm));
        }
        assert!(!Kind::Deposit.supported(base, Family::Evm));
    }

    #[test]
    fn sends_only_the_list_command_without_environment_or_input() {
        let fake = Fake::new(&format!(
            "/usr/bin/env > \"${{0%/*}}/env\"; printf '%s\\n' \"$@\" > \"${{0%/*}}/args\"\n\
             /bin/cat > \"${{0%/*}}/input\"; printf '%s\\n' '{EMPTY}'"
        ));
        assert_eq!(fake.profiles(), Ok(vec![]));
        let db = fake.dir.join("-wallet.db");
        assert_eq!(
            fs::read_to_string(fake.dir.join("args")).unwrap(),
            format!("--db\n{}\nlist\n", db.display())
        );
        assert_eq!(fs::read(fake.dir.join("input")).unwrap(), b"");
        // The shell itself sets these. Nothing comes from the app.
        let env = fs::read_to_string(fake.dir.join("env")).unwrap();
        for line in env.lines() {
            let name = line.split('=').next().unwrap();
            assert!(["PWD", "OLDPWD", "SHLVL", "_"].contains(&name), "{line}");
        }
    }

    #[test]
    fn refuses_a_missing_or_linked_reader() {
        let fake = Fake::new("");
        let reader = fake.dir.join(READER);
        fs::rename(&reader, fake.dir.join("sigmoid")).unwrap();
        assert!(matches!(Backend::in_dir(&fake.dir), Err(Error::Reader(_))));
        std::os::unix::fs::symlink("sigmoid", &reader).unwrap();
        assert!(matches!(Backend::in_dir(&fake.dir), Err(Error::Reader(_))));
    }

    #[test]
    fn wallet_requires_exact_success_and_limits_errors() {
        let request = || Write::Create {
            name: "demo".into(),
            chain: "eth".into(),
            network: "mainnet".into(),
            address: "address".into(),
            path: "path".into(),
        };
        let run = |script: &str| {
            let fake = Fake::new(script);
            Backend::in_dir(&fake.dir)
                .unwrap()
                .write(&fake.dir.join("-wallet.db"), request())
        };
        let reply = "echo v1:eth:mainnet:address:path";
        assert_eq!(run(reply), Ok("demo".into()));
        assert!(run(&format!("{reply}; echo extra")).is_err());
        assert!(run(&format!("{reply}; exit 1")).is_err());
        assert_eq!(
            run("printf 'invalid\\tpath\\nmore\\n' >&2; exit 1"),
            Err(Error::Write("invalidpath".into()))
        );
        assert_eq!(
            run(&format!("echo '{}' >&2", "a".repeat(201))),
            Err(Error::Write("a".repeat(200)))
        );
    }

    #[test]
    fn refuses_private_arguments_even_without_the_form() {
        let fake = Fake::new(": > \"${0%/*}/started\"");
        let backend = Backend::in_dir(&fake.dir).unwrap();
        let request = Write::Bitcoin {
            name: "watch".into(),
            network: "signet".into(),
            port: "38332".into(),
            cookie: "/cookie".into(),
            receive: "wpkh(xprv)".into(),
            change: "change".into(),
            kind: Import::Plain,
        };
        assert_eq!(
            backend.write(&fake.dir.join("-wallet.db"), request),
            Err(Error::Write(WARNING.into()))
        );
        assert!(!fake.dir.join("started").exists());
        fs::remove_file(fake.dir.join(WALLET)).unwrap();
        std::os::unix::fs::symlink(READER, fake.dir.join(WALLET)).unwrap();
        assert!(matches!(Backend::in_dir(&fake.dir), Err(Error::Reader(_))));
    }

    #[test]
    fn only_the_evm_anchor_accepts_a_public_hash() {
        let fake = Fake::new("printf '%s\\n' \"$@\" > \"${0%/*}/args\"; echo synced");
        let backend = Backend::in_dir(&fake.dir).unwrap();
        let db = fake.dir.join("-wallet.db");
        let anchor = format!("0x{}", "aB".repeat(32));
        let mut p = Profile {
            name: "alice".into(),
            chain: "eth".into(),
            network: "sepolia".into(),
            address: "address".into(),
            path: "path".into(),
            selected: false,
            asset: "evm:11155111:native".into(),
        };
        let scan = || Scan::Evm {
            block: anchor.clone(),
            count: "100".into(),
        };
        let cancel = AtomicBool::new(false);
        backend.sync(&db, &p, "8545", scan(), &cancel).unwrap();
        let args = fake.dir.join("args");
        assert_eq!(
            fs::read_to_string(&args).unwrap(),
            format!(
                "--db\n{}\nevm-sync\nalice\n8545\n{anchor}\n100\n",
                db.display()
            )
        );
        fs::remove_file(&args).unwrap();
        for bad in [
            Scan::Evm {
                block: anchor[2..].into(),
                count: "100".into(),
            },
            Scan::Evm {
                block: anchor.clone(),
                count: anchor.clone(),
            },
            Scan::Solana {
                limit: anchor.clone(),
            },
            Scan::Core {
                start: anchor.clone(),
            },
            Scan::Bitcoin {
                cookie: "/cookie".into(),
                wallet: anchor.clone(),
                birthday: "0".into(),
                gap: "20".into(),
            },
            Scan::Bitcoin {
                cookie: "/cookie".into(),
                wallet: "watch".into(),
                birthday: anchor.clone(),
                gap: "20".into(),
            },
            Scan::Bitcoin {
                cookie: "/cookie".into(),
                wallet: "watch".into(),
                birthday: "0".into(),
                gap: anchor.clone(),
            },
            Scan::Bitcoin {
                cookie: anchor.clone().into(),
                wallet: "watch".into(),
                birthday: "0".into(),
                gap: "20".into(),
            },
        ] {
            assert_eq!(
                backend.sync(&db, &p, "8545", bad, &cancel),
                Err(Error::Write(WARNING.into()))
            );
        }
        assert_eq!(
            backend.sync(&db, &p, &anchor, scan(), &cancel),
            Err(Error::Write(WARNING.into()))
        );
        p.name = anchor;
        assert_eq!(
            backend.write(&db, Write::Select(p.clone())),
            Err(Error::Write(WARNING.into()))
        );
        assert!(matches!(
            backend.account(&db, &p, Family::Evm),
            Err(Error::Write(_))
        ));
        assert!(!args.exists());
    }

    #[test]
    fn cancels_a_running_sync_even_if_the_wallet_is_silent() {
        let fake = Fake::new("echo ready > \"${0%/*}/started\"; exec /bin/sleep 30");
        let backend = Backend::in_dir(&fake.dir).unwrap();
        let db = fake.dir.join("-wallet.db");
        let p = Profile {
            name: "alice".into(),
            chain: "sol".into(),
            network: "devnet".into(),
            address: "address".into(),
            path: "path".into(),
            selected: false,
            asset: "sol:devnet:native".into(),
        };
        let cancel = Arc::new(AtomicBool::new(false));
        let signal = cancel.clone();
        let start = Instant::now();
        let worker = thread::spawn(move || {
            backend.sync(
                &db,
                &p,
                "8899",
                Scan::Solana {
                    limit: "100".into(),
                },
                &signal,
            )
        });
        while !fake.dir.join("started").exists() {
            assert!(start.elapsed() < Duration::from_secs(5));
            thread::yield_now();
        }
        cancel.store(true, Ordering::Relaxed);
        assert!(matches!(worker.join().unwrap(),Err(Error::Write(e)) if e.contains("cancelled")));
        assert!(start.elapsed() < Duration::from_secs(5));
    }

    #[test]
    fn refuses_a_reply_outside_the_contract() {
        for json in [
            "",
            "not json",
            r#"{"version":2,"ok":true,"command":"list","result":{"profiles":[]}}"#,
            r#"{"version":1,"ok":true,"command":"balance","result":{"profiles":[]}}"#,
            r#"{"version":1,"ok":true,"command":"list"}"#,
            r#"{"version":1,"ok":true,"command":"list","result":{"profiles":[]},"error":{"code":"a","message":"b"}}"#,
            // The exit status says success, so an error reply is a mismatch.
            r#"{"version":1,"ok":false,"command":"list","error":{"code":"storage","message":"x"}}"#,
        ] {
            assert!(matches!(reply(json), Err(Error::Contract(_))), "{json}");
        }
        assert!(matches!(
            Fake::new(&format!("echo '{EMPTY}'; exit 1")).profiles(),
            Err(Error::Contract(_))
        ));
        assert!(matches!(
            Fake::new(&format!("echo '{EMPTY}'; echo '{EMPTY}'")).profiles(),
            Err(Error::Contract(_))
        ));
    }

    #[test]
    fn accepts_new_fields_and_reports_refusals() {
        assert_eq!(
            reply(
                r#"{"version":1,"ok":true,"command":"list","result":{"profiles":[],"new":"1"},"more":true}"#
            ),
            Ok(vec![])
        );
        let refused = Fake::new(
            r#"echo '{"version":1,"ok":false,"command":"list","error":{"code":"later","message":"No"}}'; exit 1"#,
        );
        assert_eq!(
            refused.profiles(),
            Err(Error::Refused {
                code: "later".into(),
                message: "No".into()
            })
        );
    }

    #[test]
    fn stops_a_reader_that_hangs() {
        for script in ["exec /bin/sleep 30", "exec >&-; exec /bin/sleep 30"] {
            let started = Instant::now();
            let fake = Fake::new(script);
            let backend = Backend {
                timeout: Duration::from_millis(500),
                ..Backend::in_dir(&fake.dir).unwrap()
            };
            assert!(matches!(
                backend.profiles(&fake.dir.join("-wallet.db")),
                Err(Error::Reader(_))
            ));
            assert!(started.elapsed() < Duration::from_secs(5));
        }
    }

    #[test]
    fn refuses_a_missing_file_or_directory() {
        let fake = Fake::new("exit 9");
        let backend = Backend::in_dir(&fake.dir).unwrap();
        assert!(matches!(
            backend.profiles(&fake.dir.join("none.db")),
            Err(Error::File(_))
        ));
        assert!(matches!(backend.profiles(&fake.dir), Err(Error::File(_))));
    }
}

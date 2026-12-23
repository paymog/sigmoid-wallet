//! The only process boundary of the app: fixed read queries to the bundled reader over pipes.

use std::{
    fmt,
    io::Read,
    path::{Path, PathBuf},
    process::{Command, ExitStatus, Stdio},
    sync::mpsc,
    thread,
    time::{Duration, Instant},
};

use serde::{Deserialize, de::DeserializeOwned};

const READER: &str = "sigmoid-view";
const VERSION: u64 = 1;
const LIMIT: u64 = 64 << 20;
const TIMEOUT: Duration = Duration::from_secs(10);

/// Every request that the app can make. There is no free-form command.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Query {
    Profiles,
}

impl Query {
    fn command(self) -> &'static str {
        match self {
            Query::Profiles => "list",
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
    /// The reader broke the version 1 contract, so its output is not shown.
    Contract(String),
    /// The reader refused the request.
    Refused { code: String, message: String },
}

impl Error {
    pub fn title(&self) -> &'static str {
        match self {
            Error::Reader(_) => "Wallet reader unavailable",
            Error::File(_) => "Cannot open this file",
            Error::Contract(_) => "Unexpected reply from the wallet reader",
            Error::Refused { .. } => "Cannot read this wallet",
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Reader(text) | Error::File(text) | Error::Contract(text) => f.write_str(text),
            Error::Refused { code, message } => write!(f, "{message} ({code})"),
        }
    }
}

#[derive(Deserialize)]
struct Envelope<T> {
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
        let reader = dir.join(READER);
        match reader.symlink_metadata() {
            Ok(meta) if meta.is_file() => Ok(Self {
                reader,
                timeout: TIMEOUT,
            }),
            Ok(_) => Err(Error::Reader(format!(
                "{} is not a regular file",
                reader.display()
            ))),
            Err(e) => Err(Error::Reader(format!("{}: {e}", reader.display()))),
        }
    }

    pub fn profiles(&self, db: &Path) -> Result<Vec<Profile>, Error> {
        self.query::<Profiles>(db, Query::Profiles)
            .map(|r| r.profiles)
    }

    fn query<T: DeserializeOwned>(&self, db: &Path, query: Query) -> Result<T, Error> {
        // An absolute path cannot be read as an option.
        let db = db
            .canonicalize()
            .map_err(|e| Error::File(format!("{}: {e}", db.display())))?;
        if !db.is_file() {
            return Err(Error::File(format!("{} is not a file", db.display())));
        }
        let mut command = Command::new(&self.reader);
        command.arg("--db").arg(&db).arg(query.command());
        let (status, output) = run(command, self.timeout)?;
        decode(status.success(), &output, query.command())
    }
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
    if reply.command != command || reply.ok != success {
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

/// Runs the reader with no input, no environment, bounded output and a deadline.
fn run(mut command: Command, timeout: Duration) -> Result<(ExitStatus, Vec<u8>), Error> {
    let failed = |e: std::io::Error| Error::Reader(e.to_string());
    let deadline = Instant::now() + timeout;
    let mut child = command
        .env_clear()
        .current_dir("/")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(failed)?;
    let stdout = child.stdout.take().expect("stdout is piped");
    let (send, output) = mpsc::channel();
    thread::spawn(move || {
        let mut bytes = Vec::new();
        let read = stdout
            .take(LIMIT + 1)
            .read_to_end(&mut bytes)
            .map(|_| bytes);
        let _ = send.send(read);
    });
    let finish = || {
        let bytes = output
            .recv_timeout(timeout)
            .map_err(|_| Error::Reader("The wallet reader did not answer in time".into()))?
            .map_err(failed)?;
        if bytes.len() as u64 > LIMIT {
            return Err(Error::Contract("The reply is too large".into()));
        }
        loop {
            match child.try_wait().map_err(failed)? {
                Some(status) => return Ok((status, bytes)),
                None if Instant::now() >= deadline => {
                    return Err(Error::Reader(
                        "The wallet reader did not exit in time".into(),
                    ));
                }
                None => thread::sleep(Duration::from_millis(1)),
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
            let reader = dir.join(READER);
            fs::write(&reader, format!("#!/bin/sh\n{script}\n")).unwrap();
            fs::set_permissions(&reader, fs::Permissions::from_mode(0o700)).unwrap();
            Self { dir }
        }

        fn profiles(&self) -> Result<Vec<Profile>, Error> {
            Backend {
                timeout: Duration::from_millis(500),
                ..Backend::in_dir(&self.dir).unwrap()
            }
            .profiles(&self.dir.join("-wallet.db"))
        }
    }

    impl Drop for Fake {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.dir);
        }
    }

    const EMPTY: &str = r#"{"version":1,"ok":true,"command":"list","result":{"profiles":[]}}"#;

    fn reply(json: &str) -> Result<Vec<Profile>, Error> {
        Fake::new(&format!("printf '%s\\n' '{json}'")).profiles()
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
            assert!(matches!(
                Fake::new(script).profiles(),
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

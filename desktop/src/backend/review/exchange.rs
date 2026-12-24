use super::*;
use base64::{Engine as _, engine::general_purpose::STANDARD};
use std::fs::File;

pub(crate) const MAX_SIGNED: usize = 1 << 20;
const CHANGED: &str = "The plan changed or cannot be read. Review it again.";
const INCOMPLETE: &str = "This payment needs more signatures or a different signing key.";
const INVALID: &str = "The file does not contain valid signatures for this plan. Check the signer, payment and network.";

#[derive(Deserialize)]
pub struct Package {
    #[serde(flatten)]
    plan: Plan,
    pub payload: String,
    pub signer: Commands,
}

#[derive(Deserialize)]
pub struct Commands {
    pub review: Vec<String>,
    pub sign: Vec<String>,
}

#[derive(Deserialize)]
struct Validation {
    identity: String,
    signed: bool,
    state: String,
    txid: String,
    submitted: serde_json::Value,
    confirmed: bool,
}

#[derive(Deserialize)]
pub struct Progress {
    identity: String,
    pub threshold: usize,
    pub complete: bool,
    pub cosigners: Vec<Cosigner>,
}

#[derive(Deserialize)]
pub struct Cosigner {
    pub fingerprint: String,
    pub path: String,
    pub signed: bool,
}

#[derive(Clone, Default)]
pub struct Signatures {
    partials: Arc<str>,
    pub progress: Option<Arc<Progress>>,
    pub signed: Option<Arc<str>>,
}

fn public_return(text: &str, family: Family) -> bool {
    // Hex and base64 can look like keys by chance. The wallet checks the contents.
    let bytes = STANDARD.decode(text).unwrap_or_default();
    match family {
        Family::Bitcoin if bytes.starts_with(b"psbt\xff") => true,
        // One signature and a message. A private key is shorter.
        Family::Solana if bytes.starts_with(&[1]) && bytes.len() > 128 => true,
        Family::Evm if text.starts_with("0x02") && (70..=518).contains(&text.len()) => {
            text.len().is_multiple_of(2) && text[2..].bytes().all(|b| b.is_ascii_hexdigit())
        }
        Family::Core if text.starts_with("{\"action\":{") && text.len() <= 2048 => {
            let Some((action, signature)) = text.split_once(",\"signature\":{\"r\":\"0x") else {
                return false;
            };
            let Some((r, rest)) = signature.split_once("\",\"s\":\"0x") else {
                return false;
            };
            let Some((s, end)) = rest.split_once("\",\"v\":") else {
                return false;
            };
            !secret(action)
                && [r, s].iter().all(|v| {
                    (1..=64).contains(&v.len()) && v.bytes().all(|b| b.is_ascii_hexdigit())
                })
                && matches!(end, "27}}" | "28}}")
        }
        _ => !secret(text),
    }
}

#[test]
fn signed_text_can_resemble_a_key() {
    let key = format!("/K{}/", "a".repeat(51));
    let signed = |head: &[u8], pad: usize| {
        let mut bytes = head.to_vec();
        bytes.resize(pad, 0);
        let mut text = STANDARD.encode(bytes) + &key;
        while !text.len().is_multiple_of(4) {
            text.push('A');
        }
        text
    };
    let bitcoin = signed(b"psbt\xff", 6);
    let solana = signed(&[1], 129);
    assert!(secret(&bitcoin) && secret(&solana));
    assert!(public_return(&bitcoin, Family::Bitcoin));
    assert!(public_return(&solana, Family::Solana));
    for private in [
        "abandon ".repeat(12),
        format!("tprv{}", "A".repeat(107)),
        format!("xprv{}", "a".repeat(108)),
        "0123456789abcdef".repeat(4),
        "0123456789abcdef".repeat(8),
        format!("K{}", "a".repeat(51)),
        format!("5{}", "a".repeat(87)),
    ] {
        for family in [Family::Bitcoin, Family::Evm, Family::Core, Family::Solana] {
            assert!(!public_return(&private, family), "{private}");
        }
    }
}

fn read_file(path: &Path, family: Family) -> Result<String, &'static str> {
    const READ: &str = "Cannot read this file.";
    if !path.is_file() {
        return Err(READ);
    }
    let mut bytes = Vec::new();
    File::open(path)
        .map_err(|_| READ)?
        .take((MAX_SIGNED + 1) as u64)
        .read_to_end(&mut bytes)
        .map_err(|_| READ)?;
    if bytes.len() > MAX_SIGNED {
        return Err("The file exceeds 1 MiB.");
    }
    if family == Family::Bitcoin && bytes.starts_with(b"psbt\xff") {
        return Ok(STANDARD.encode(bytes));
    }
    let mut text = String::from_utf8(bytes).map_err(|_| INVALID)?;
    text.truncate(text.trim_end().len());
    if !public_return(&text, family) {
        return Err("This file may contain a secret. Choose a signed file only.");
    }
    if text.is_empty() || text.contains(['\n', '\r', '\0']) {
        return Err(INVALID);
    }
    Ok(text)
}

pub fn save(db: &Path, path: &Path, text: &str) -> Result<(), &'static str> {
    const FAILED: &str = "Cannot save the file. Check the folder and free space.";
    if path
        .canonicalize()
        .ok()
        .is_some_and(|p| Some(p) == db.canonicalize().ok())
    {
        return Err("Choose a different file. This is the wallet.");
    }
    let mut file =
        tempfile::NamedTempFile::new_in(path.parent().ok_or(FAILED)?).map_err(|_| FAILED)?;
    writeln!(file, "{text}").map_err(|_| FAILED)?;
    file.as_file().sync_all().map_err(|_| FAILED)?;
    file.persist(path).map_err(|_| FAILED)?;
    Ok(())
}

pub fn filename(path: &Path) -> String {
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    if secret(&name) || name.chars().any(char::is_control) {
        "Selected file".into()
    } else {
        name.into_owned()
    }
}

impl Validation {
    fn valid(&self, plan: &Plan) -> bool {
        self.identity == plan.identity
            && self.signed
            && self.state == plan.state
            && if plan.state == "prepared" {
                self.submitted == false
            } else {
                self.submitted.is_null()
            }
            && !self.confirmed
    }
}

impl Backend {
    pub fn submit(
        &self,
        db: &Path,
        profile: &Profile,
        plan: &Plan,
        node: Node,
        signed: Arc<str>,
    ) -> Result<(), &'static str> {
        let retry = plan.state != "prepared";
        let current = self
            .review(db, profile, &plan.name, Some(&plan.identity), None)
            .map_err(|_| CHANGED)?;
        let allowed = if retry {
            current.allowed(&plan.identity, true)
        } else {
            current.may_export(&plan.identity)
        };
        if current.facts.plan != *plan || !allowed {
            return Err(CHANGED);
        }
        let saved = self.outcome(db, profile, &plan.name).map_err(|_| CHANGED)?;
        if saved.identity != plan.identity
            || if retry {
                !saved.allows("retry")
            } else {
                saved.outcome != "unsent"
            }
        {
            return Err(CHANGED);
        }
        let checked: Validation = self.checked(db, plan, "validate-return", signed.clone())?;
        if !checked.valid(plan) {
            return Err(INVALID);
        }
        let mut cmd = self.wallet_command(db, "submit-plan")?;
        cmd.args([
            "1",
            &plan.name,
            &plan.identity,
            &plan.profile,
            &plan.network,
            &node.port,
        ]);
        if let Some(cookie) = node.cookie {
            cmd.arg(cookie);
        }
        if retry {
            cmd.arg("--retry");
        }
        let output = run(cmd, Wait::Signed(signed)).map_err(|_| UNKNOWN)?;
        match decode::<Validation>(output.status.success(), &output.stdout, "submit-plan") {
            Ok(r)
                if r.signed
                    && r.identity == plan.identity
                    && !r.state.is_empty()
                    && (current.family == Family::Core) == r.txid.is_empty()
                    && (current.family == Family::Bitcoin || r.txid == checked.txid)
                    && (r.submitted == true
                        || (!r.confirmed
                            && (r.state == "expired" && r.submitted.is_null()
                                || r.state == "rejected" && r.submitted == false))) =>
            {
                Ok(())
            }
            Err(Error::Refused { code, .. }) if code == "usage" || code == "no_plan" => {
                Err(CHANGED)
            }
            _ => Err(UNKNOWN),
        }
    }

    pub fn current(&self, db: &Path, plan: &Plan) -> Result<Package, &'static str> {
        let current: Package = self
            .query(db, Query::Plan, Some(&plan.name))
            .map_err(|_| CHANGED)?;
        if current.plan != *plan {
            return Err(CHANGED);
        }
        Ok(current)
    }

    fn wallet_command(&self, db: &Path, command: &str) -> Result<Command, &'static str> {
        let mut cmd = Command::new(&self.wallet);
        cmd.arg("--db")
            .arg(database(db).map_err(|_| CHANGED)?)
            .arg(command);
        Ok(cmd)
    }

    pub fn export(
        &self,
        db: &Path,
        plan: &Plan,
        multi: bool,
    ) -> Result<(Package, Option<Progress>), &'static str> {
        if plan.state != "prepared" {
            return Err(CHANGED);
        }
        let package = self.current(db, plan)?;
        if plan.chain == "btc" {
            let mut cmd = self.wallet_command(db, "export-device")?;
            cmd.arg(&plan.name);
            let checked = run(cmd, Wait::Deadline(self.timeout))
                .map_err(|_| "Cannot run the Bitcoin device checks.")?;
            if !checked.status.success()
                || checked.stdout.strip_suffix(b"\n") != Some(package.payload.as_bytes())
            {
                return Err(
                    "Bitcoin device checks failed. Check the funding transactions and key details. Nothing was saved.",
                );
            }
        }
        let progress = multi
            .then(|| self.progress(db, plan, Arc::from("")))
            .transpose()?;
        Ok((package, progress))
    }

    fn checked<T: DeserializeOwned>(
        &self,
        db: &Path,
        plan: &Plan,
        command: &str,
        input: Arc<str>,
    ) -> Result<T, &'static str> {
        let mut cmd = self.wallet_command(db, command)?;
        cmd.args([
            "1",
            &plan.name,
            &plan.identity,
            &plan.profile,
            &plan.network,
        ]);
        if plan.state != "prepared" {
            cmd.arg("--retry");
        }
        let output =
            run(cmd, Wait::Signed(input)).map_err(|_| "The wallet could not check the file.")?;
        decode(output.status.success(), &output.stdout, command).map_err(|error| match error {
            Error::Refused { code, .. } if code == "usage" || code == "no_plan" => CHANGED,
            Error::Refused { message, .. } if message == "No signatures in the partial PSBT" => {
                "This file is unsigned."
            }
            Error::Refused { message, .. }
                if message
                    == "Incomplete signatures, or a key or sighash type outside the saved plan" =>
            {
                INCOMPLETE
            }
            Error::Refused { message, .. }
                if message == "A signature does not verify against the saved plan" =>
            {
                "A signature is invalid for this plan."
            }
            Error::Refused { message, .. }
                if message == "Returned transaction differs from approved payment" =>
            {
                "This file is for a different payment."
            }
            Error::Refused { message, .. } if message == "Wrong signer or modified EVM payment" => {
                "The signer, payment or network differs from this plan."
            }
            _ => INVALID,
        })
    }

    fn progress(&self, db: &Path, plan: &Plan, input: Arc<str>) -> Result<Progress, &'static str> {
        let report: Progress = self.checked(db, plan, "cosigners", input)?;
        if report.identity != plan.identity {
            return Err(CHANGED);
        }
        if report.threshold == 0
            || report.threshold > report.cosigners.len()
            || report.cosigners.iter().any(|c| {
                c.fingerprint.len() != 8
                    || !c.fingerprint.bytes().all(|b| b.is_ascii_hexdigit())
                    || !c.path.starts_with("m/48'")
                    || !c.path[1..]
                        .bytes()
                        .all(|b| b.is_ascii_digit() || b"/'".contains(&b))
            })
        {
            return Err(INVALID);
        }
        Ok(report)
    }

    fn accept_file(
        &self,
        db: &Path,
        plan: &Plan,
        multi: bool,
        text: String,
        state: &mut Signatures,
    ) -> Result<(), &'static str> {
        let current = self.current(db, plan)?;
        let unsigned = text == current.payload;
        let mut next = Signatures::default();
        let text: Arc<str> = text.into();
        let signed: Arc<str> = if multi {
            let parts: Arc<str> = if state.partials.is_empty() {
                text.clone()
            } else if state.partials.lines().any(|p| p == &*text) {
                state.partials.clone()
            } else if state.partials.len() + 1 + text.len() > MAX_SIGNED {
                return Err("The combined files exceed 1 MiB.");
            } else {
                format!("{}\n{text}", state.partials).into()
            };
            let mut cmd = self.wallet_command(db, "combine")?;
            cmd.arg(&plan.name);
            let combined = run(cmd, Wait::Signed(parts.clone()))
                .map_err(|_| "Cannot combine these files. The limit is 1 MiB.")?;
            let validation = if combined.status.success() {
                std::str::from_utf8(&combined.stdout)
                    .map_err(|_| INVALID)?
                    .trim_end()
                    .into()
            } else {
                text
            };
            next.partials = parts;
            validation
        } else {
            text
        };
        let validation = self.checked::<Validation>(db, plan, "validate-return", signed.clone());
        if multi {
            let report = self.progress(db, plan, next.partials.clone())?;
            let complete = report.complete;
            next.progress = Some(Arc::new(report));
            if !complete {
                match validation {
                    Err(INCOMPLETE) => {
                        *state = next;
                        return Ok(());
                    }
                    Err(e) => return Err(e),
                    Ok(_) => return Err(INVALID),
                }
            }
        }
        let reply = validation.map_err(|e| {
            if unsigned && e != CHANGED {
                "This file is unsigned."
            } else {
                e
            }
        })?;
        if !reply.valid(plan) {
            return Err(INVALID);
        }
        next.signed = Some(signed);
        *state = next;
        Ok(())
    }

    pub fn import_files(
        &self,
        db: &Path,
        plan: &Plan,
        family: Family,
        multi: bool,
        paths: Vec<PathBuf>,
        state: &mut Signatures,
    ) -> Result<(), String> {
        if !multi && paths.len() != 1 {
            return Err("Choose one signed file.".into());
        }
        let mut errors = Vec::new();
        for path in paths {
            if let Err(e) = read_file(&path, family)
                .and_then(|text| self.accept_file(db, plan, multi, text, state))
            {
                errors.push(format!("{}: {e}", filename(&path)));
                if e == CHANGED {
                    *state = Signatures::default();
                    break;
                }
            }
        }
        if errors.is_empty() {
            Ok(())
        } else {
            Err(errors.join("\n"))
        }
    }
}

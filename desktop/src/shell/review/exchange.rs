use super::*;
use crate::backend::{Commands, Progress, Signatures, filename, save};
use gpui_kit::component::label::Label;

#[derive(Default)]
pub(in crate::shell) struct Exchange {
    pub(super) signatures: Signatures,
    instructions: Option<(String, Commands)>,
    error: Option<String>,
    receipt: Option<String>,
    pub(super) busy: bool,
    pub(super) retry: bool,
    pub(super) confirming: bool,
    pub(super) pending: Option<Task<()>>,
}

#[derive(Clone, Copy, PartialEq)]
enum Action {
    Export,
    Import,
    Save,
}

fn command(args: &[String]) -> String {
    args.iter()
        .map(|s| {
            if s.bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"-_/".contains(&c))
            {
                s.clone()
            } else if s.starts_with("m/")
                && s.bytes().all(|c| c.is_ascii_digit() || b"m/'".contains(&c))
            {
                format!("\"{s}\"")
            } else {
                format!("'{}'", s.replace('\'', "'\\''"))
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}

impl Exchange {
    pub(super) fn render(&self, cx: &mut Context<Shell>) -> impl IntoElement + use<> {
        let mut buttons = div().flex().flex_wrap().gap_2();
        for (action, id, text) in [
            (Action::Export, "export", "Export for signing"),
            (Action::Import, "import", "Import signed file"),
            (Action::Save, "save-combined", "Save combined PSBT"),
        ] {
            if self.retry && action != Action::Import {
                continue;
            }
            if action == Action::Save
                && (self.signatures.signed.is_none() || self.signatures.progress.is_none())
            {
                continue;
            }
            buttons = buttons.child(
                Button::new(id)
                    .label(text)
                    .disabled(self.busy)
                    .when(
                        action == Action::Save
                            || (action == Action::Export
                                && self.instructions.is_none()
                                && self.signatures.signed.is_none()),
                        |b| b.primary(),
                    )
                    .on_click(cx.listener(move |this, _, _, cx| this.exchange(action, cx))),
            );
        }
        if self.signatures.signed.is_some() {
            buttons = buttons.child(
                Button::new("send")
                    .label(if self.retry { "Retry" } else { "Send payment" })
                    .primary()
                    .disabled(self.busy)
                    .on_click(cx.listener(Shell::confirm_payment)),
            );
        }
        let mut section = div()
            .flex()
            .flex_col()
            .gap_2()
            .flex_shrink_0()
            .child(buttons);
        if let Some(error) = &self.error {
            section =
                section.child(label("exchange-error", error.clone()).text_color(cx.theme().danger));
        }
        if let Some(receipt) = &self.receipt {
            section = section.child(label("receipt", receipt.clone()));
        }
        if let Some(Progress {
            threshold,
            cosigners,
            ..
        }) = self.signatures.progress.as_deref()
        {
            let mut text = format!(
                "{threshold} of {} signatures required per input",
                cosigners.len()
            );
            for signer in cosigners {
                let status = if signer.signed {
                    "Signed every input"
                } else if self.signatures.signed.is_some() {
                    "Not needed"
                } else {
                    "Outstanding"
                };
                text.push('\n');
                text.push_str(&signer.fingerprint);
                if cosigners
                    .iter()
                    .filter(|c| c.fingerprint == signer.fingerprint)
                    .nth(1)
                    .is_some()
                {
                    text.push(' ');
                    text.push_str(&signer.path);
                }
                text.push_str("  ·  ");
                text.push_str(status);
            }
            section = section.child(label("cosigners", text).font_medium());
        }
        if let Some((name, commands)) = &self.instructions {
            let mut text = format!(
                "Saved {name}. Review it on your device or offline computer. Use the file as input for both commands. Replace CODE with the review code."
            );
            if self.signatures.progress.is_some() {
                text.push_str(" Replace FILE with the enrolled descriptor file.");
            }
            text.push_str(" Save the signed output and import it here.");
            section = section.child(label("instructions", text));
            for (id, args) in [
                ("offline-review", &commands.review),
                ("offline-sign", &commands.sign),
            ] {
                section = section.child(
                    Label::new(command(args))
                        .id(id)
                        .selectable(true)
                        .font_family(cx.theme().mono_font_family.clone())
                        .text_sm(),
                );
            }
        }
        section
    }
}

impl Shell {
    fn exchange(&mut self, action: Action, cx: &mut Context<Self>) {
        let (
            Some(View::Payment(name, review, state)),
            State::Ready(profiles),
            Ok(backend),
            Some(file),
        ) = (&mut self.reviewing, &self.state, &self.backend, &self.file)
        else {
            return;
        };
        if state.busy
            || state.confirming
            || !review.allowed(review.identity(), state.retry)
            || (state.retry && action != Action::Import)
        {
            return;
        }
        let family = review.family;
        let multi = !state.retry
            && family == Family::Bitcoin
            && profiles[self.chosen].path.starts_with("m/48'");
        let (db, backend, plan, name) = (
            file.clone(),
            backend.clone(),
            review.facts.plan.clone(),
            name.clone(),
        );
        let mut signatures = state.signatures.clone();
        state.busy = true;
        state.error = None;
        state.receipt = None;
        self.snapshot_load = Some(cx.spawn(async move |this, cx| {
            let mut instructions = None;
            let mut receipt = None;
            let result: Result<(), String> = async {
                if action == Action::Import {
                    let prompt = cx.update(|cx| {
                        cx.prompt_for_paths(PathPromptOptions {
                            files: true,
                            directories: false,
                            multiple: multi,
                            prompt: Some("Import signed file".into()),
                        })
                    });
                    let Some(paths) = prompt
                        .await
                        .ok()
                        .and_then(Result::ok)
                        .ok_or("Cannot open the file picker.")?
                    else {
                        return Ok(());
                    };
                    let mut updated = signatures.clone();
                    let (next, result) = cx
                        .background_spawn(async move {
                            let result = backend.import_files(
                                &db,
                                &plan,
                                family,
                                multi,
                                paths,
                                &mut updated,
                            );
                            (updated, result)
                        })
                        .await;
                    signatures = next;
                    return result;
                }
                let combined = action == Action::Save;
                let (db, backend, plan, package) = cx
                    .background_spawn(async move {
                        let package = backend.export(&db, &plan, multi);
                        (db, backend, plan, package)
                    })
                    .await;
                let (package, progress) =
                    package.inspect_err(|_| signatures = Signatures::default())?;
                let suggested = if combined {
                    format!("{name}-signed.psbt")
                } else if family == Family::Bitcoin {
                    format!("{name}.psbt")
                } else {
                    format!("{name}.txt")
                };
                let prompt = cx.update(|cx| {
                    cx.prompt_for_new_path(db.parent().unwrap_or(&db), Some(&suggested))
                });
                let Some(path) = prompt
                    .await
                    .ok()
                    .and_then(Result::ok)
                    .ok_or("Cannot open the save panel.")?
                else {
                    return Ok(());
                };
                let filename = filename(&path);
                let text = if combined {
                    signatures
                        .signed
                        .clone()
                        .ok_or("Import signatures first.")?
                } else {
                    package.payload.into()
                };
                let (current, saved) = cx
                    .background_spawn(async move {
                        let current = backend.current(&db, &plan).is_ok();
                        (
                            current,
                            if current {
                                save(&db, &path, &text)
                            } else {
                                Err("The plan changed. Review it again.")
                            },
                        )
                    })
                    .await;
                if !current {
                    signatures = Signatures::default();
                }
                saved?;
                if combined {
                    receipt = Some(format!("Saved {filename}."));
                } else {
                    if signatures.progress.is_none() {
                        signatures.progress = progress.map(Arc::new);
                    }
                    instructions = Some((filename, package.signer));
                }
                Ok(())
            }
            .await;
            let _ = this.update(cx, |this, cx| {
                if let Some(View::Payment(_, _, state)) = &mut this.reviewing {
                    state.busy = false;
                    state.error = result.err();
                    state.receipt = receipt;
                    state.signatures = signatures;
                    if instructions.is_some()
                        || state.signatures.signed.is_some()
                        || state.error.is_some() && state.signatures.progress.is_none()
                    {
                        state.instructions = instructions;
                    }
                    cx.notify();
                }
            });
        }));
        cx.notify();
    }
}

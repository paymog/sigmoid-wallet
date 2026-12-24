use super::*;
use crate::backend::{Receive, Reservation, ReservedAddress};
use gpui_kit::{Bounds, ClipboardItem, canvas, component::label::Label, fill, point, rgb, size};
use qrcodegen::{QrCode, QrCodeEcc};

#[derive(Default)]
pub(super) struct View {
    destination: Option<Rc<Destination>>,
    copied: bool,
    pending: Option<Task<()>>,
    addresses: Vec<ReservedAddress>,
    loading: Option<Task<()>>,
    copied_row: Option<usize>,
    scroll: gpui_kit::ScrollHandle,
}

pub(super) struct Destination {
    address: String,
    warning: Option<String>,
    code: QrCode,
}

impl Destination {
    fn new(address: String, warning: Option<String>) -> Result<Rc<Self>, Error> {
        let code = QrCode::encode_text(&address, QrCodeEcc::Medium)
            .map_err(|_| Error::Contract("The address is too long.".into()))?;
        Ok(Rc::new(Self {
            address,
            warning,
            code,
        }))
    }

    fn modules(&self, mut draw: impl FnMut(i32, i32)) {
        for y in 0..self.code.size() {
            for x in 0..self.code.size() {
                if self.code.get_module(x, y) {
                    draw(x + 4, y + 4);
                }
            }
        }
    }

    fn qr(self: &Rc<Self>) -> impl IntoElement + use<> {
        let destination = self.clone();
        let side = self.code.size() + 8;
        let unit = px((205 / side) as f32);
        div()
            .id("qr")
            .role(Role::Image)
            .aria_label(format!("Receive address: {}", self.address))
            .test_support()
            .size(unit * side as f32)
            .flex_shrink_0()
            .bg(rgb(0xffffff))
            .child(
                canvas(
                    |_, _, _| (),
                    move |bounds, _, window, _| {
                        destination.modules(|x, y| {
                            let origin = bounds.origin + point(unit * x as f32, unit * y as f32);
                            window.paint_quad(fill(Bounds::new(origin, size(unit, unit)), rgb(0)));
                        });
                    },
                )
                .size_full(),
            )
    }
}

impl Shell {
    pub(super) fn receive(&mut self, _: &ClickEvent, window: &mut Window, cx: &mut Context<Self>) {
        let State::Ready(rows) = &self.state else {
            return;
        };
        let p = &rows[self.chosen];
        self.error = None;
        let destination = if self.family == Family::Bitcoin {
            let settings = self
                .settings
                .entry((p.name.clone(), self.family))
                .or_insert_with(|| Settings::new(p, self.family, "", window, cx));
            settings
                .reserved
                .as_ref()
                .filter(|(network, first, _)| network == &p.network && first == &p.address)
                .map(|(_, _, d)| d.clone())
        } else {
            match Destination::new(p.address.clone(), None) {
                Ok(d) => Some(d),
                Err(e) => {
                    self.error = Some(e.to_string());
                    cx.notify();
                    return;
                }
            }
        };
        self.receiving = Some(View {
            destination,
            ..View::default()
        });
        if self.family == Family::Bitcoin {
            self.load_addresses(cx);
        }
        cx.notify();
    }

    fn load_addresses(&mut self, cx: &mut Context<Self>) {
        let (State::Ready(rows), Ok(backend), Some(file), Some(view)) =
            (&self.state, &self.backend, &self.file, &mut self.receiving)
        else {
            return;
        };
        let (backend, file, profile) = (backend.clone(), file.clone(), rows[self.chosen].clone());
        let reply = cx.background_spawn(async move { backend.addresses(&file, &profile) });
        view.loading = Some(cx.spawn(async move |this, cx| {
            let result = reply.await;
            let _ = this.update(cx, |this, cx| {
                let view = this.receiving.as_mut().unwrap();
                view.loading = None;
                view.copied_row = None;
                match result {
                    Ok(rows) => view.addresses = rows,
                    Err(e) => this.error = Some(format!("Could not read reserved addresses. {e}")),
                }
                cx.notify();
            });
        }));
    }

    fn reserve(&mut self, event: &ClickEvent, window: &mut Window, cx: &mut Context<Self>) {
        let (State::Ready(rows), Ok(backend), Some(file), Some(view)) =
            (&self.state, &self.backend, &self.file, &mut self.receiving)
        else {
            return;
        };
        if event.click_count() != 1
            || view.pending.is_some()
            || view.destination.is_some()
            || self.family != Family::Bitcoin
        {
            return;
        }
        let p = &rows[self.chosen];
        let settings = self
            .settings
            .get_mut(&(p.name.clone(), self.family))
            .unwrap();
        settings.reserved = None;
        let (port, cookie) = match (settings.port(cx), settings.cookie_path()) {
            (Ok(port), Ok(cookie)) => (port, cookie),
            (Err(msg), _) | (_, Err(msg)) => {
                self.error = Some(msg.into());
                cx.notify();
                return;
            }
        };
        let request = Receive {
            name: p.name.clone(),
            network: p.network.clone(),
            port,
            cookie,
        };
        let (network, first) = (p.network.clone(), p.address.clone());
        let (backend, file) = (backend.clone(), file.clone());
        self.error = None;
        self.focus.focus(window, cx);
        let reply = cx.background_spawn(async move { backend.receive(&file, request) });
        // Leaving this view drops the task, even if the helper has already committed.
        view.pending = Some(cx.spawn(async move |this, cx| {
            let result = reply
                .await
                .and_then(|Reservation { address, warning }| Destination::new(address, warning));
            let _ = this.update(cx, |this, cx| {
                let view = this.receiving.as_mut().unwrap();
                view.pending = None;
                match result {
                    Ok(d) => {
                        view.destination = Some(d.clone());
                        this.current_settings().unwrap().reserved = Some((network, first, d));
                    }
                    Err(e) => this.error = Some(format!("Could not reserve an address. {e}")),
                }
                this.load_addresses(cx);
                cx.notify();
            });
        }));
        cx.notify();
    }
}

impl View {
    pub(super) fn render(
        &self,
        p: &Profile,
        family: Family,
        settings: Option<&Settings>,
        cx: &mut Context<Shell>,
    ) -> gpui_kit::AnyElement {
        let network = network_name(p, family);
        let scroll = self.scroll.clone();
        let mut pane = div()
            .id("receive-view")
            .size_full()
            .overflow_y_scroll()
            .p_4()
            .flex()
            .flex_col()
            .gap_3()
            .track_scroll(&self.scroll)
            .capture_key_down(move |event, window, cx| {
                let key = event.keystroke.key.as_str();
                if event.is_held && matches!(key, "enter" | "space") {
                    cx.stop_propagation();
                }
                if matches!(key, "pageup" | "pagedown") {
                    let page = scroll.bounds().size.height * 0.9;
                    let mut offset = scroll.offset();
                    offset.y += if key == "pageup" { page } else { -page };
                    scroll.set_offset(offset);
                    window.refresh();
                    cx.stop_propagation();
                }
            })
            .child(
                div()
                    .flex()
                    .items_center()
                    .justify_between()
                    .flex_shrink_0()
                    .child(
                        div()
                            .flex_1()
                            .min_w_0()
                            .child(format!("Receive · {}", p.name)),
                    )
                    .child(Button::new("back").label("Balances").on_click(cx.listener(
                        |this, _, window, cx| {
                            this.receiving = None;
                            this.prompt = None;
                            this.error = None;
                            this.focus.focus(window, cx);
                            cx.notify();
                        },
                    ))),
            )
            .child(
                div()
                    .id("network")
                    .role(Role::Heading)
                    .aria_label(network.clone())
                    .test_support()
                    .text_2xl()
                    .font_semibold()
                    .flex_shrink_0()
                    .child(network),
            );
        if let Some(d) = &self.destination {
            let mut actions = div()
                .flex()
                .flex_col()
                .items_start()
                .gap_3()
                .flex_1()
                .min_w_0()
                .when_some(d.warning.clone(), |pane, text| {
                    pane.child(
                        div()
                            .id("discovery")
                            .role(Role::Alert)
                            .aria_label(text.clone())
                            .test_support()
                            .flex_shrink_0()
                            .text_color(cx.theme().danger)
                            .child(text),
                    )
                })
                .child(
                    Button::new("copy")
                        .primary()
                        .label(if self.copied {
                            "Address copied"
                        } else {
                            "Copy address"
                        })
                        .on_click(cx.listener(|this, _, _, cx| {
                            if let Some(view) = &mut this.receiving
                                && let Some(d) = &view.destination
                            {
                                cx.write_to_clipboard(ClipboardItem::new_string(d.address.clone()));
                                view.copied = true;
                                cx.notify();
                            }
                        })),
                );
            if family == Family::Bitcoin {
                actions = actions.child(Button::new("new-address").label("New address…").on_click(
                    cx.listener(|this, _, _, cx| {
                        let view = this.receiving.as_mut().unwrap();
                        view.destination = None;
                        view.copied = false;
                        cx.notify();
                    }),
                ));
            }
            pane = pane
                .child(
                    Label::new(d.address.clone())
                        .id("destination")
                        .selectable(true)
                        .font_family(cx.theme().mono_font_family.clone())
                        .flex_shrink_0(),
                )
                .child(
                    div()
                        .flex()
                        .gap_4()
                        .flex_shrink_0()
                        .child(d.qr())
                        .child(actions),
                );
        } else if self.pending.is_some() {
            pane = pane.child("Reserving an address… If you leave now, the wallet may skip an address. This is harmless.");
        } else if let Some(settings) = settings {
            pane = pane.child(div().flex_shrink_0().child("Sync first to check for used addresses. Verify each new address on your signing device."))
                .child(div().flex_shrink_0().child(settings.port_field())).child(settings.cookie_field(cx))
                .child(div().flex().flex_shrink_0().child(Button::new("reserve").primary().label("Reserve new address").on_click(cx.listener(Shell::reserve))));
        }
        if self.loading.is_some() {
            pane = pane.child("Loading reserved addresses…");
        } else if !self.addresses.is_empty() {
            pane = pane.child(balances::label(
                "reserved",
                "Receive addresses · Check with your signer before use.".into(),
            ));
            for (i, row) in self.addresses.iter().enumerate() {
                let index = &row.index;
                let text = row
                    .address
                    .as_deref()
                    .unwrap_or("Address not saved. It may not have been reserved.");
                let mut item = div()
                    .flex()
                    .flex_col()
                    .items_start()
                    .flex_shrink_0()
                    .gap_1()
                    .child(balances::label(
                        ("address", i),
                        format!("Index {index}: {text}"),
                    ));
                if row.address.is_some() {
                    let action = if self.copied_row == Some(i) {
                        format!("Copied address {index}")
                    } else {
                        format!("Copy address {index}")
                    };
                    item = item.child(Button::new(("copy-address", i)).label(action).on_click(
                        cx.listener(move |this, _, _, cx| {
                            if let Some(view) = &mut this.receiving
                                && let Some(address) = &view.addresses[i].address
                            {
                                cx.write_to_clipboard(ClipboardItem::new_string(address.clone()));
                                view.copied_row = Some(i);
                                cx.notify();
                            }
                        }),
                    ));
                }
                pane = pane.child(item);
            }
        }
        pane.into_any_element()
    }
}

#[cfg(test)]
#[test]
fn decodes_drawn_modules() {
    let address = "bcrt1qsrxz7k3sgx8lhpkvjzzp0ca9k9kvy5tzw7pj8g5mq4pe63gpjffsgs2md8";
    let d = Destination::new(address.into(), None).unwrap();
    let side = (d.code.size() + 8) as usize;
    let mut pixels = vec![false; side * side];
    d.modules(|x, y| pixels[y as usize * side + x as usize] = true);
    let mut image = rqrr::PreparedImage::prepare_from_bitmap(side * 5, side * 5, |x, y| {
        pixels[y / 5 * side + x / 5]
    });
    let grids = image.detect_grids();
    assert_eq!(grids.len(), 1);
    assert_eq!(grids[0].decode().unwrap().1, address);
}

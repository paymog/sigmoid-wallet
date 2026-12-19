# Proof inventory

Baseline: [f76a113](https://github.com/paymog/sigmoid-wallet/tree/f76a113). The CI loop selects `PROOF.bend` and `*-proof.bend` at the root and one directory down. This inventory counts a module once, including declarations it fills from `LAWS.bend`. See [payment paths](PAYMENTS.md) for the actual effects. This is a snapshot, not a count of current guarantees.

**Exact** means a two-way decision, equality or construction on the stated domain. **Conditional** means a conclusion under acceptance or external premises. **Layer** means supporting lemmas, not an end-to-end guarantee. **Trace** means a property over a sequence of operations. A fixture checks one concrete value. The scope after each classification matters: even an exact construction can have a broken caller.

## Shared code

| Module | Goal and evidence | What could still go wrong |
| --- | --- | --- |
| `spend/ledger-proof.bend` | Trace. `rolling_cap` assumes a fixed per-asset cap, an initial sum within it at the last entry and a query no earlier than the final entry. `fresh_exactly` assumes a fresh lookup and nondecreasing time. It checks both resulting sums, including the fee in native usage. `identity` assumes no newer row has the given code. It compares the asset and the exact payment and fee amounts. `replay` and `conflict` assume the corresponding lookup result and nondecreasing time. `effect` and `prefix` cover the atomic payment and fee row and all traces. `canonical` assumes a successful parse. `roundtrip` assumes validity, LF-free lines, space-free fields and decimal round-trips for times, amounts and fees. | The window uses chronologically ordered entries. No proof covers the native asset mapping, decimal conversion, filesystem durability, lock exclusion, the clock or the signing callback. |
| `spend/rules-proof.bend` | Exact codec. `roundtrip` assumes `valid`; `canonical` assumes a successful parse. `wrong_version` rejects every text without the version 1 header. For any rules and query, `find_exact` proves the returned asset has the requested ID or no asset has it. | The lookup law does not prove uniqueness. Validation, decimal conversion to a 256-bit word, file IO and SHA-256 are outside these proofs. |
| `spend/facts-proof.bend` | `canonical` assumes only a successful parse. `roundtrip` assumes valid IDs, LF-free lines and successful decimal round-trips for the fee and each amount. | No proof covers the integer codec, sum overflow or the origin of the facts. |
| `spend/allow-proof.bend` | `allowed_exactly` requires all field conditions and permits an empty payment list. `no_reasons_exactly` equates allowance to an empty reason list. Neither needs a premise. `mixed_refused` assumes lookup finds a rule and one recipient fails its test, with arbitrary payments before and after. | Uses the rules lookup and recipient predicate. Does not verify change, action extraction, diagnostics or signing. |
| `spend/ceiling-proof.bend` | `allowed_exactly` covers all rules, asset IDs, totals, fees, times and optional quotes. It requires readable base-unit caps and compares both word values as naturals. With fiat enabled, both quotes must be valid, match the asset and currency, include the time and convert within the fiat caps. | Uses the supplied total, fee, parsed cap values, native asset mapping and quote validity predicate. Does not prove the source of any input. |
| `spend/quote-proof.bend` | `roundtrip` assumes a valid quote. `canonical` assumes a successful parse. `window_exact` covers all endpoints and times. `value_exact` assumes both ratio fields decode to words. It rejects exactly a zero divisor or a product at least 2²⁵⁶. Otherwise the result times the divisor covers the product, and its predecessor falls short whenever the result is positive. | No proof of decimal parsing, quote installation, price accuracy or clock accuracy. |
| `spend/second-proof.bend` | `threshold_exactly` assumes lookup succeeds and the enabled threshold decodes. `allowed_exactly` covers all inputs in both directions. `self_refused` rejects the signer's own key whenever approval is required. `message_injective` assumes LF-free codes. `roundtrip` assumes valid fields and LF-free lines. `canonical` assumes a successful parse. | The proof compares message text before hashing. It assumes the caller supplies the actual signer key, review code, time and verification result. It does not prove decimal conversion, BIP32, SHA-256, BIP340, IO or one-time use. |
| `spend/decision-proof.bend` | Exact. `checks_exactly` covers all rules, optional evidence and contexts. It requires facts, a successful total, both allowance predicates and no second approval errors. `reserved_exactly` requires an empty list and an append or duplicate. | Checks the shipped predicates, not the source of their inputs or the text of diagnostics. |
| `authorization-proof.bend` | `signs_exactly`, `review_then_sign` and `same_request` cover pure dispatch. `rules_binding` separates frames with different single-line digests for a fixed valid scope, signer and text. `facts_binding` recovers canonical facts text for a fixed single-line scope, signer and digest if both decimal lengths are single-line and round-trip. `enrolled_exactly` and `spending_exactly` characterize callback selection for any request, mode and supplied results. `signed_step` assumes the gate signs with the result of the joint payment and fee reservation. It excludes refusal and gives the effect of `apply`. | Assumes pure hash and assessment continuations. No proof covers collisions, state lookup, IO ordering, persistence or the match between a reservation and the payment. |
| `PROOF.bend` | Authorization, exact. `only_approved` and `every_approved` cover permission. `signing_gate` specifies dispatch with a digest continuation. Packed substitution needs a collision for different encodable requests. | The theorem supplies a pure digest callback. It does not prove the IO callback invokes its continuation, that a human approved, or that a submitted CLI value satisfies every encoding premise. |
| `frame-proof.bend` | Authorization layer. `recover` separates framed fields. | Newlines in identity fields would make separators ambiguous without validation. |
| `validation-proof.bend` | Authorization layer. `result`, `optional` and `guard` cover continuation behavior. | A caller could omit a guard entirely. |
| `address-proof.bend` | Intent layer. Successful verified renderings round-trip. | Always returning no rendering would satisfy a success-only claim. |
| `amount-word-proof.bend` | Intent layer. Little-endian bit extraction and bounds. | An incorrect choice of byte slice upstream would still decode. |
| `amount-proof.bend` | Intent layer. Exact decimal value and canonical digits. | Does not choose an asset scale. |
| `amount-display-proof.bend` | Intent layer. Word-to-display conversion and canonical representation. | Does not prove that a caller printed this value. |
| `decoding-proof.bend` | Intent layer. Accepted hex and base64 normalization. `mixed_case_hex`, `padded_base64` and `rejects_base64_pad_bits` are examples. | Uniqueness does not establish acceptance of all canonical inputs. |
| `decoding-json-proof.bend` | Intent layer. Accepted spot fields, validation and suffix conditions. | Does not verify the external JSON parser or escape decoder. |
| `derivation-bip32-proof.bend` | Recovery trace. `seed.transcript` relates derivation requests and supplied replies. | A bad cryptographic reply is still a reply. No chain discovery follows from derivation. |
| `derivation-wallet-proof.bend` | Recovery trace. SLIP10, public-key and EVM checksum requests. | Seed conversion, primitives and selection of the correct saved path are outside the trace. |

## Bitcoin

| Module | Goal and evidence | What could still go wrong |
| --- | --- | --- |
| `bitcoin/PROOF.bend` | Intent and recovery layers. Transaction and PSBT round trips, canonicality, distinct keys, unsigned inputs, finalization, sighash dependencies, addresses, mnemonic indices, extended keys and paths. | Codec domains have validity premises. Sighash invariance under NONE, SINGLE or ANYONECANPAY is not authorization to use them. Two failed computations can agree. Pure finalization is not the Core RPC used online. |
| `btc/PROOF.bend` | Intent and conservation layers. Displayed outputs, funding selection, script correspondence, ALL preimage pieces, checked totals, fee and coverage decisions. | Separately valid indices and outputs do not show that the job signed the reviewed input. BIP143 does not commit to other input amounts. |
| `btc/policy-proof.bend` | Conditional. `reviewed_spend` connects [single-key](btc/commitment-proof.bend) and [multisig](btc/threshold-proof.bend) messages to the same ordered outputs used for policy evidence. Payments are exactly the non-change rows in order. Their sum plus change and the checked fee equals the input total over naturals. | Requires a selected input and previous output at the same index, equal counts, one address and change flag per output, successful totals and fee checks, and output total ≤ input total < 2⁶⁴. Assumes previous transaction verification, address rendering, change classification and IO dispatch. |
| `btc/address-proof.bend` | Intent layer. Address forms for supported scripts. | A network prefix does not identify the source of a PSBT. |
| `btc/amount-proof.bend` | Intent layer. Wire amounts and displayed values. | Does not establish that a previous output exists. |
| `wallet/fee-proof.bend` | Conservation, conditional bound. `never_understate` covers upward rounding. | A rate twice as high would still meet a lower bound. |
| `wallet/payment-proof.bend` | Conservation, exact admission on nonempty parsed outputs and a supplied rate. Weight rounding covers the computed weight. | A wrong witness estimate could still round correctly. |
| `wallet/weight-proof.bend` | `single_key` and `multisig` bound serialized BIP141 weight. `short_output` preserves one-byte prefixes. `relay_increment` covers the rounded fee in U64 arithmetic. `change_value` preserves the quote. | Counts must fit two bytes. Inputs need 32-byte IDs, empty scriptSigs and bounded witnesses. The check does not prove that saved maps describe those witnesses or that U64 arithmetic cannot wrap. |
| `wallet/select-proof.bend` | Conservation, conditional. Selected proposals have distinct eligible inputs and conserve value. `first_fit` covers a qualifying head. | It does not prove that every fundable prefix is found or that the payment total matches serialized outputs. |
| `wallet/control-proof.bend` | Authorization, exact. `all_inputs` and `accepts_permitted` characterize outpoint admission. | Policy lists supplied from SQLite can be stale. |
| `wallet/psbt-proof.bend` | Intent, exact construction. `payment_preserved` projects the unsigned transaction for supplied funding, recipients and change. | A caller can supply someone else's change or the wrong change amount. |
| `wallet/keypath-proof.bend`, `wallet/device-plan-proof.bend` | `origin_roundtrip` recovers the fingerprint and path. `prepared_parent` binds the checked ID. `built_ready` derives the wire round trips for single-key plans. | Requires four-octet fingerprints, 32-bit path steps, owned origins, valid parents, checked IDs, matching spent outputs and representable transaction fields. The digest provider and preparation IO are external. |
| `wallet/evidence-proof.bend`, `wallet/coverage-proof.bend` | `first_origin` reads the first path. `cosigned_origins` and `cosigned_change` bind all listed plain origins to the expected cosigners and one branch and index. Change carries the sorted witness script and pays its P2WSH script. | Requires the child-key uniqueness check and well-formed encoded origins. Public key derivation and SHA-256 are external. |
| `wallet/replacement-proof.bend` | Conservation, exact replacement formula and conditional output accounting. | The original recipient/change split and input sum must themselves be correct. |
| `wallet/package-proof.bend` | Conservation, exact parent and child fee decision. | A claimed parent fee is not evidence of ancestry. |
| `wallet/preflight-proof.bend` | Intent, exact agreement on non-witness bytes in both directions. | Two transactions can have different witnesses and identical non-witness bytes. |
| `wallet/merge-proof.bend` | Authorization trace. A successful merge requires transaction agreement and one output per aligned input. It keeps all entries and appends only listed SIGHASH_ALL signatures for new keys. A conflicting signature fails. | Lookup checks the first entry for a key. The merge does not validate prior entries, verify signatures or require a quorum. |
| `wallet/submission-proof.bend` | Authorization, exact network and checked-byte equality. | Supplying the wrong saved row defeats the intended binding without breaking equality. |
| `wallet/cursor-proof.bend` | Recovery trace. Exact exhaustion, freshness and restored cursor floors. | The lower bound needs the saved high-water mark. An unused address leaves no chain record. |
| `wallet/gap-proof.bend` | Recovery, exact stopping predicate over observed activity. | A payment after a gap longer than the scan limit need not be observed. |
| `wallet/ledger-proof.bend` | Lifecycle and conservation. Duplicate observation is idempotent. Spendable credit agrees with a checked sum. | An intervening conflict or detached block is not a duplicate observation. |
| `wallet/chain-proof.bend` | Lifecycle, conditional inverse. `restore` rewinds one valid next block. | Not a proof of arbitrary interleavings, reservation updates or persisted chain membership. |

## Ethereum and HyperEVM

| Module | Goal and evidence | What could still go wrong |
| --- | --- | --- |
| `evm/PROOF.bend` | Intent, conditional review and signature insertion plus `native_payment` construction. | A success-only parser theorem permits rejection. The construction covers a specific native shape, not every supported signing invocation. |
| `evm/address-proof.bend` | Intent, conditional recipient recovery. Wrong-recipient and leading-zero vectors are fixtures. | Rejection of every address would satisfy the conditional part. |
| `evm/amount-proof.bend` | Intent layer. Decimal value and canonical form. `zero` is a fixture for empty bytes. | One empty input cannot establish general monetary correctness. |
| `evm/asset-proof.bend` | Authorization, exact identity checks. | Matching identifiers cannot establish contract semantics. |
| `evm/field-proof.bend` | Intent layer. Tagged fields, addresses and native-only restrictions. | Isolated field checks do not enforce envelope order. |
| `evm/frame-proof.bend` | Intent layer. Short and long RLP frame bodies. | A framed body may contain unsupported calls. |
| `evm/parse-proof.bend` | Intent layer. Guarded parsing and split evidence. | Parsing boundaries do not imply semantic admission. |
| `evm/transfer-proof.bend` | Intent layer. Integer and address extraction and transfer assembly. | No statement about private-key selection or gas affordability. |
| `evm/policy-proof.bend` | `policy_matches_preimage` combines both decoder agreements with the exact payment fields and checked gas product for any supplied signer. | Assumes the signer identity, byte conversion and arithmetic. Does not prove contract behavior or IO. |
| `evm/token-proof.bend` | Intent, exact canonical check and conditional review agreement. `canonical_transfer` accepts reconstructed bytes. | This converse starts from a payment record, not arbitrary raw input through the parser. A contract may return true without paying. |
| `wallet/evm-auth-proof.bend` | Authorization, exact recovered-sender and signed-packet equality. | Recovery itself is a native effect. Equality does not check a nonce is free. |
| `wallet/evm-domain-proof.bend` | Authorization and recovery. Chain and genesis match both ways. Genesis reachability is conditional. | A trusted starting hash and a complete observation window are separate requirements. |

## Solana

| Module | Goal and evidence | What could still go wrong |
| --- | --- | --- |
| `sol/PROOF.bend` | Intent, conditional reviewed signature replacement plus acceptance of a canonical empty slot. | Accepting a slot does not mean every supported message parses. A 64-byte value need not be a valid signature. |
| `sol/account-proof.bend` | Intent layer. Account parsing and consumption. | A parsed account is not proof of its on-chain owner. |
| `sol/address-proof.bend` | Intent layer. Rendering and a leading-zero fixture. | One vector does not prove all public keys render. |
| `sol/amount-proof.bend` | Intent layer. Eight-octet amount display. | Correct lamport conversion does not select a token precision. |
| `sol/asset-proof.bend` | Authorization, exact comparison of mint, owner and precision. | Program ownership, state and RPC authenticity are not part of that equality. |
| `sol/build-proof.bend` | Intent, exact field projections for fixed-width keys and blockhash. Approval scopes distinguish two clusters. | No guarantee that the supplied blockhash came from that cluster. |
| `sol/instruction-proof.bend` | Intent layer. Native instruction parsing and truncation. | Does not establish SPL authorization. |
| `sol/policy-proof.bend` | For successful native parses, the full instruction vector maps to ordered payments. For a valid checked encoding, the signed mint, owner and units determine the token payment. Both set the one-signature fee. | Assumes correctly derived accounts and the current fee schedule. Does not prove live ownership, ATA derivation or IO. |
| `sol/request-proof.bend` | Intent layer. Native preparation agrees with the request specification. | Caller-selected payer and trusted blockhash still need checks. |
| `sol/returned-proof.bend` | Authorization, exact canonical return and conditional saved-message recovery. | The 64-byte signature premise is a length check, not Ed25519 verification. |
| `sol/token-proof.bend` | Intent, conditional checked-transfer agreement and acceptance of constructed messages. | The same supplied record drives both sides. No proof derives the record from raw bytes or verifies the foreign curve predicate. |
| `wallet/sol-history-proof.bend` | Recovery, exact completeness flag for a supplied page and pruning boundary. | A short but dishonest page can pass. |

## HyperCore

| Module | Goal and evidence | What could still go wrong |
| --- | --- | --- |
| `hype/PROOF.bend` | Intent layer. `spot_send_agreement` relates action observations to the specification. | Does not establish execution, cryptographic authenticity or that every valid JSON document reaches this action. |
| `hype/address-proof.bend` | Intent, conditional recipient recovery with two case fixtures. | Specific letter cases are not a proof of parser completeness. |
| `hype/asset-proof.bend` | Authorization, exact matching against reviewable metadata. | A proxy can misreport metadata. |
| `hype/attempt-proof.bend` | Lifecycle trace. `once_if_requested` counts decisions starting unposted across arbitrary submit/status commands. | A decision is not an HTTP delivery. Lost replies do not prove settlement. |
| `hype/build-proof.bend` | Intent, exact offline action construction. | Correct wire fields do not prove balance after holds or timestamp freshness. |
| `hype/policy-proof.bend` | `spot_policy` assumes the eight-place decimal specification returns a nonzero U64. Widening preserves its value. The gate receives the signer, network, token ID, destination, units and zero fee. Only its continuation supplies the typed action and nonce to the signature provider. `recover_facts` recovers the payment decision inputs from every generated preimage and the signer. | Assumes the checked U64 reader, validated action and correct IO gate. Does not prove JSON parsing, cryptography or exchange fees. |

No module alone proves a wallet-wide invariant. In particular the public build omits secrets by construction, not by a theorem. The CI verdict covers checked Bend definitions, not the shell allowlist, generated native code, storage engine, RPC observations or a user's interpretation of the display.

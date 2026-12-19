# bitcoin

Sigmoid maintains the protocol and proofs here. The original [bend-kit source](https://github.com/paymog/bend-kit/tree/73f906cb/bitcoin) corresponds to the last published package, `bend-kit-bitcoin@0.1.8.0`.

Bitcoin transactions: the legacy serialization and the SegWit serialization of BIP144, with txid and wtxid, the signature hashes of BIP143 (SegWit v0) and BIP341 (Taproot key path), PSBT v0 (BIP174, with the BIP371 Taproot fields), addresses, BIP39 mnemonics, BIP32 HD keys, Taproot output keys, and the PSBT finalizer and extractor. `tx.bend` is the pure codec, `sighash.bend` the pure signature messages, `psbt.bend` the pure PSBT codec, `address.bend` the pure scripts and addresses, `bip39.bend` the pure word indices, `english.bend` the wordlist, and `bip32.bend` the pure path text and extended key codec. `address.bend` imports `bend-kit-bech32@0.1.0.2` and `bend-kit-base58@0.1.0.1`. `bitcoin.bend` adds the hashes and the Base58Check checksum through `bend-kit-crypto@0.2.3.0`. All import `bend-kit-bytes@0.3.3.5`.

| def | gives |
|---|---|
| `Tx.serialize.bytes(tx: Tx.Tx) -> Bytes.Bytes` | The BIP144 form when any input has a witness, else the legacy form. |
| `Tx.parse.bytes(b: Bytes.Bytes) -> Maybe<&2, Tx.Tx>` | The transaction, or `None` when the octets are not exactly what `serialize` makes. |
| `Tx.serialize(tx)`, `Tx.parse(xs)` | The same, over a `List<&2, Nat>` of octets. |
| `Tx.serialize.legacy(tx)` | The legacy form, without witnesses. |
| `Btc.hash256(b: Bytes.Bytes)` | Double SHA-256. |
| `Btc.txid(tx)`, `Btc.wtxid(tx)` | `hash256` of the legacy form and of the full form (BIP141), in internal byte order. Block explorers show them reversed. |
| `Btc.sighash.bip143(tx, i, sc, a, t)` | The BIP143 sighash of input `i`, which spends script code `sc` holding amount `a`, with sighash type `t`. |
| `Btc.sighash.bip341(tx, i, prevs, t, annex)` | The BIP341 key path sighash of input `i`. `prevs` are the outputs that the inputs spend, in input order. `annex` is `None` or `Some{octets}` starting with `0x50`. |
| `Sig.bip143(...)`, `Sig.bip341(...)` | The same messages before hashing, as a list of `Raw` pieces and `Hashed` or `Hashed2` pieces (SHA-256 or double SHA-256 of their octets). |
| `Psbt.parse.base64(s)`, `Psbt.serialize.base64(p)` | A PSBT from and to the base64 text that wallets exchange. |
| `Psbt.parse(xs)`, `Psbt.serialize(p)` | The same, over octets. `parse` returns `None` for malformed octets and for a PSBT that breaks a BIP174 or BIP371 rule. |
| `Psbt.tx(p)` | The unsigned transaction. |
| `Psbt.input(p, i)`, `Psbt.output(p, i)`, `Psbt.with_input(p, i, m)` | Read a map, or replace an input map. |
| `Psbt.get(m, key)`, `Psbt.put(m, key, value)` | Read or set any entry of a map, typed or not. |
| `Psbt.in.non_witness_utxo`, `in.witness_utxo`, `in.partial_sigs`, `in.sighash_type`, `in.bip32_derivations`, `in.tap_key_sig`, `in.tap_bip32_derivations`, `in.tap_internal_key` | The typed input fields for signing. |
| `Psbt.out.bip32_derivations`, `out.tap_internal_key`, `out.tap_bip32_derivations` | The typed output fields. |
| `Psbt.in.add_partial_sig(m, pubkey, sig)`, `Psbt.in.add_tap_key_sig(m, sig)` | Add a signature to an input map. |
| `Psbt.in.finalize(m)`, `Psbt.finalize(p)` | The BIP174 input finalizer: a Taproot key path signature becomes the witness `[sig]`, and one P2WPKH partial signature becomes `[sig, pubkey]`. It clears the signing fields and keeps the UTXOs and unknown fields. An input that is already final stays as it is. Any other input (multisig, P2SH, legacy) gives `None`, and so does `finalize` when one input does. |
| `Psbt.extract(p)` | The BIP174 transaction extractor: the network transaction, or `None` unless every input has a final scriptSig or witness. |
| `Addr.Network` | `Main`, `Test`, `Signet`, or `Regtest`. |
| `Addr.Script` | `P2PKH{hash}`, `P2WPKH{hash}`, or `P2TR{key}`, with a 20-octet hash or a 32-octet x-only output key. `Addr.script(s)` gives the scriptPubKey octets, and `Addr.script.of(xs)` reads them back. |
| `Btc.address(n, s)` | The address of script `s` on network `n`: Base58Check for P2PKH, bech32 (BIP173) for P2WPKH, bech32m (BIP350) for P2TR. |
| `Btc.address.script(n, a)` | The script of address `a`, or `None` when the address is for another network, has a bad checksum, or is not one of the three kinds. |
| `Addr.segwit.encode(n, v, prog)`, `Addr.segwit.decode(n, a)` | Any SegWit address, version 0 to 16, by the BIP173 and BIP350 rules. |
| `Btc.base58check.encode(payload)`, `Btc.base58check.decode(s)` | Base58Check text; `decode` gives `None` on a bad checksum. |
| `Btc.wif.encode(n, key)`, `Btc.wif.decode(n, s)` | A 32-octet private key as WIF for a compressed public key. |
| `Addr.to5(xs)`, `Addr.from5(vs)` | BIP173 `convertbits` from octets to 5-bit groups and back; `from5` refuses padding that `to5` never makes. |
| `Btc.mnemonic(ent)` | The BIP39 English mnemonic of 16, 20, 24, 28, or 32 octets of entropy. |
| `Btc.mnemonic.check(s)` | The entropy of mnemonic `s`, or `None` unless every word is an English BIP39 word, the words are split by single spaces, and the checksum matches. |
| `Btc.mnemonic.seed(s, pass)` | The 64-octet seed: PBKDF2-HMAC-SHA512 of the UTF-8 NFKD mnemonic, with salt `"mnemonic" ++ pass` in NFKD, and 2048 rounds. NFKD comes from `bend-kit-unicode@0.1.1.0`. |
| `English.english()` | The 2048 English words, in BIP39 order. |
| `Bip39.indices(wl, ws)`, `Bip39.words(wl, ix)`, `Bip39.split(s)`, `Bip39.phrase(ws)` | Words to positions in a word list and back, and a phrase to words and back. |
| `Bip39.to_indices(ent, cs)`, `Bip39.from_indices(ix)` | Entropy and checksum bits to 11-bit word indices, and back to a `Split{entropy, checksum}`. `from_indices` refuses an index of 2048 or more and a word count other than 12, 15, 18, 21, or 24. |
| `Bip32.path.show(p)`, `Bip32.path.read(s)` | A derivation path to text such as `m/84'/1'/0'/0/5` and back. A path is a list of `Step{index, hard}`; each index is below 2^31, and `'` marks a hardened step. |
| `Bip32.ext.octets(e)`, `Bip32.ext.read(xs)` | An extended key `Ext{version, depth, parent, child, chain, key}` to its 78 octets and back. `key` is `Private{32 octets}` or `Public{33 octets}`. |
| `Btc.ext.encode(e)`, `Btc.ext.decode(s)` | An extended key to xprv, xpub, tprv, or tpub text and back. `decode` refuses a bad checksum, length, version, key prefix, a depth-0 key with a parent or child number, and a key off the curve. |
| `Btc.master(n, seed)` | The BIP32 master key of a seed: HMAC-SHA512 under the key `"Bitcoin seed"`. It fails when the left half is zero or not below the group order. |
| `Btc.ckd(e, i, hard)` | The child at index `i` (below 2^31): CKDpriv for a private key, CKDpub for a public key. It fails for a hardened child of a public key, and for an invalid child (BIP32 says to use the next index). |
| `Btc.neuter(e)`, `Btc.derive(path, e)` | The extended public key of an extended key, and the key at a path below `e`. |
| `Btc.taproot.tweak(internal, root)`, `Btc.taproot.output_key(internal, root)` | The BIP341 `TapTweak` hash of a 32-octet x-only internal key and an optional Merkle root, and the 32-octet x-only output key. Pass `None` for a key with no script tree (BIP86). |
| `Btc.taproot.seckey(k, root)` | The secret key that signs for the key path of the output key of `k`. |
| `Btc.p2wpkh.script(pub)`, `Btc.p2tr.script(internal, root)` | The P2WPKH script of a 33-octet compressed public key, and the P2TR script of an x-only internal key. Pass the result to `Btc.address`. |

A `Psbt` is `Psbt{global, inputs, outputs}`. Each map is a list of `Entry{key, value}` in file order, so unknown keys survive a round trip. The getters read the entries they know.

`Psbt.parse` refuses, besides malformed octets:

- a missing unsigned transaction, or one with a script or a witness on an input;
- a map with the same key twice;
- too few or too many input and output maps for the unsigned transaction;
- a known key with extra key data, or a known value of the wrong size or shape: every invalid PSBT in the BIP174 and BIP371 test vectors.

A `Tx` is `Tx{version, inputs, outputs, locktime}`. An input is `TxIn{OutPoint{txid, vout}, script, sequence, witness}`, where `witness` is a list of stack items. An output is `TxOut{Sats{hi, lo}, script}`; the amount is `hi * 2^32 + lo` satoshis, split because a native `Nat` past 2^48 crashes. Octets are `Nat` values below 256.

`parse` refuses:

- trailing octets, and input that ends early;
- a transaction with no inputs;
- the SegWit marker when every witness is empty;
- a CompactSize that a shorter form could hold, and the 9-octet CompactSize form, so sizes stay below 2^32.

These rules make the encoding one-to-one.

The sighash functions fail, instead of signing a fixed value, when:

- input `i` does not exist;
- the type is `SINGLE` and output `i` does not exist (BIP143 would commit zeros for the outputs, and BIP341 refuses it too);
- for BIP341, the type is not `0x00`–`0x03` or `0x81`–`0x83`, `prevs` does not have one output per input (it may differ with `ANYONECANPAY`), or the annex does not start with `0x50`.

## Laws

`LAWS.bend` states universal laws over every input. `PROOF.bend` proves all of them with no unsafe or foreign code (`bend PROOF.bend --verdict` prints `ALL PROOFS CHECK`).

- `roundtrip`: for every `Valid` transaction `tx`, `parse(serialize(tx)) == Some{tx}`. `Valid` means at least one input, a 32-octet txid in each outpoint, and every number and count within 32 bits. It covers both forms.
- `canonical`: for every list of octets `bs`, whenever `parse(bs) == Some{tx}`, `serialize(tx) == bs`. Parse accepts only the octets that serialize makes, so two different octet strings never parse to the same transaction.

The sighash laws say what a signature commits to. A `Hashed` piece stands for its hash, so the laws assume SHA-256 has no collisions.

- `acp_143`, `acp_341`: with `ANYONECANPAY`, the message stays the same when every other input (and, for BIP341, every other spent output) changes.
- `none_143`, `none_341`: with `NONE`, the message stays the same when the outputs change.
- `single_143`, `single_341`: with `SINGLE`, the message stays the same when any output other than output `i` changes.
- `commits_143`: two equal BIP143 messages for the same input sign the same script code and the same amount.
- `commits_341`: two equal BIP341 messages for the same input spend the same output, with the same amount and script.

The PSBT laws:

- `psbt_roundtrip`: every PSBT that keeps the BIP174 and BIP371 rules, unknown keys included, parses back from its serialization. Each key must be non-empty and each length must fit 32 bits.
- `psbt_canonical`: whenever `parse(bs) == Some{p}`, `serialize(p) == bs`.
- `psbt_distinct`: no map of a parsed PSBT has the same key twice.
- `psbt_unsigned`: no input of the unsigned transaction of a parsed PSBT has a script or a witness.
- `finalize_extract`: for every PSBT whose input maps each hold one signer's result (a Taproot key signature, or one P2WPKH signature with the output it spends), `extract(finalize(p))` is the unsigned transaction with each witness set to `[sig]` or `[sig, pubkey]` and no scriptSig.
- `finalize_keeps`: `finalize` changes only the input maps; the global map and the output maps stay.

The address laws:

- `convert_roundtrip`: `from5(to5(xs)) == Some{xs}` for every list of octets.
- `convert_canonical`: whenever `from5(vs) == Some{xs}`, `to5(xs) == vs`.
- `segwit_roundtrip`: for every valid witness version and program, the address for network `n` decodes on network `n2` to the same version and program exactly when the two networks share a hrp (testnet and signet share `tb`), and to `None` otherwise.
- `p2pkh_roundtrip`: a P2PKH address for network `n` decodes on network `n2` to its key hash and checksum exactly when the two networks share a version octet, and to `None` otherwise. The checksum is foreign code, so the law takes it as given, and `bitcoin.bend` checks it.

The BIP39 laws:

- `index_roundtrip`: for every word list, whenever `indices(wl, ws) == Some{ix}`, `words(wl, ix) == Some{ws}`.
- `mnemonic_roundtrip`: for every strength and every entropy of that size, with checksum bits of the right length, `from_indices(to_indices(ent, cs))` gives the entropy and checksum bits back.
- `mnemonic_canonical`: whenever `from_indices(ix)` gives `Split{ent, cs}`, `to_indices(ent, cs) == ix`.

The checksum and the seed are foreign code, so no law covers them.

The BIP32 laws:

- `path_roundtrip`: every path with indices below 2^31 reads back from its text.
- `ext_roundtrip`: every extended key with fields of the BIP32 sizes reads back from its 78 octets.

Child keys and fingerprints go through `bend-kit-secp256k1@0.1.0.1` and `hash160` from crypto, which are foreign code, so no law covers them; the BIP32 vectors check them.

The Taproot tweaks also go through `secp256k1`, so the BIP341 and BIP86 vectors check them.

`serialize.bytes` and `parse.bytes` convert through `Bytes.to_string` and `Bytes.from_string`, whose round trips `bytes` proves. The hashes are foreign code, so no law covers them. `check.bend` checks the block 170 transaction and the BIP143 native P2WPKH transaction against txids and wtxids from python-bitcoinlib, and runs seven rejection cases. It checks the BIP143 native P2WPKH sighash, every key path `sigHash` in BIP341 `wallet-test-vectors.json`, and four refused messages. It parses every valid PSBT of BIP174 and BIP371 and serializes it back to the same base64, rejects every invalid one, compares each typed getter with an independent reading of each map, adds a Taproot key signature through `put`, decodes every valid BIP350 address and rejects every invalid one, renders each BIP341 `scriptPubKey` vector as its address and back, checks P2PKH, WIF, and a bad checksum, and runs every English vector of the Trezor `python-mnemonic` `vectors.json` (mnemonic, check, and seed with passphrase `TREZOR`), five refused mnemonics, every Japanese vector of bip32JP `test_JP_BIP39.json` (seed and BIP32 root key, with NFKD of the mnemonic and passphrase), and a passphrase in NFC and NFD that must give one seed. It decodes and encodes back every extended key of BIP32 test vectors 1 to 4, refuses every invalid key of vector 5, derives every private and public key of vectors 1 to 4 from its seed, derives each unhardened child from its parent xpub alone, and reads back every vector path. It checks the tweak, output key, and address of every BIP341 `scriptPubKey` vector, and the tweaked secret key and signature of every BIP341 key path vector. It derives the BIP84 and BIP86 receive and change addresses from their mnemonic. It signs the P2WPKH input of the BIP143 transaction from a PSBT, finalizes it, and extracts the exact signed transaction. It runs the BIP174 extractor vector, and it refuses to finalize the BIP174 multisig PSBT or to extract an unsigned input.

`bench/` compares Bend with Rust, Bun, and Python.

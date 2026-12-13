# Sigmoid

Sigmoid is an experimental offline signer written in Bend. Its first chain is Bitcoin (`btc`). It supports signet and regtest only.

**Use disposable test keys.** Signing is automatic. There is no confirmation prompt. Sigmoid does not broadcast transactions or store a wallet. It does not protect secrets in process memory. Environment variables can be visible to other processes.

## Build and try it

Use Bend 2.0.40, OpenSSL 3 and libsecp256k1 with Schnorr support. If Bend cannot find the libraries, set `BEND_LIBCRYPTO` and `BEND_LIBSECP256K1` to their shared library paths.

```sh
bend sigmoid.bend -o sigmoid && \
  ./sigmoid btc --help
```

Set `SIGMOID_MNEMONIC` to an English BIP39 phrase. `SIGMOID_PASSPHRASE` is optional. This example uses a publicly known test phrase:

```sh
export SIGMOID_MNEMONIC='abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about' && \
  ./sigmoid btc xpub --network signet --path "m/84'/1'/0'" && \
  ./sigmoid btc address --network signet --path "m/84'/1'/0'/0/0"
```

`xpub` prints the account tpub and the receive descriptor. Use Bitcoin Core's `getdescriptorinfo` to add its checksum before import. Use `86'` instead of `84'` for Taproot. Address paths end in `/0/index` for receive or `/1/index` for change.

```sh
./sigmoid btc sign --network signet < unsigned.psbt > signed.psbt
```

Both files contain base64 PSBT v0 text. Sigmoid prints destinations, amounts and the fee to stderr. It checks supplied previous transactions against outpoints. When only a witness UTXO is present, the fee depends on the amounts supplied by the PSBT creator. Verify them independently. A PSBT does not identify its network. Never reuse a test seed on mainnet.

Sigmoid signs matching BIP84 P2WPKH and BIP86 Taproot key-path inputs. It requires UTXO data for every input, checks derived public keys and scripts, and accepts only SIGHASH_ALL or the Taproot default. Unsupported output scripts stop signing. For reproducible tests, Schnorr signing uses zero auxiliary data.

## Test

`python3 check.py` checks a mixed-input PSBT against signatures from embit and exercises refusal cases. For an end-to-end test, put Bitcoin Core 30.2 binaries and `jq` on PATH:

```sh
./core-test.sh regtest && \
  ./core-test.sh private-signet
```

Each run starts a disconnected node, imports both descriptors into a watch-only wallet, mines disposable coins and signs two spends. Core must finalize both and return `allowed: true` from `testmempoolaccept`. No transaction is broadcast. For a funded public signet wallet, see `./core-test.sh --help`.

## Adding a chain

`sigmoid.bend` dispatches the first argument before reading secrets. Each chain implements `run(args: List<String>) -> IO(Unit)` in its own directory. `input.bend` handles secret input and stdin. Keep network selection, key derivation, transaction decoding, review and signing in the chain module. A new chain does not need to use Bitcoin paths, keys or PSBTs.

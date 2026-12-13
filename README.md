# Sigmoid

Sigmoid is an experimental offline signer written in Bend. It derives addresses and signs test transactions for Bitcoin, Ethereum, Solana and Hyperliquid.

**Use disposable test keys.** Sigmoid does not broadcast transactions or store a wallet. It does not protect secrets in process memory. Environment variables can be visible to other processes.

## Build and try it

Use Bend 2.0.40, OpenSSL 3 with `KECCAK-256` (tested on 3.6.5), libsecp256k1 with Schnorr and recovery support, and libsodium for Ed25519. To override library discovery, set `BEND_LIBCRYPTO`, `BEND_LIBSECP256K1` or `BEND_LIBSODIUM` to a shared library path.

```sh
bend sigmoid.bend -o sigmoid && \
  ./sigmoid --help
```

Set `SIGMOID_MNEMONIC` to an English BIP39 phrase. `SIGMOID_PASSPHRASE` is optional. This example uses a publicly known test phrase:

```sh
export SIGMOID_MNEMONIC='abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about' && \
  ./sigmoid eth address --network sepolia && \
  ./sigmoid sol address --network devnet && \
  ./sigmoid hype address --network testnet && \
  ./sigmoid btc xpub --network signet --path "m/84'/1'/0'" && \
  ./sigmoid btc address --network signet --path "m/84'/1'/0'/0/0"
```

## Signing

Run `review` first. It prints the details to stderr and a SHA-256 code to stdout without signing. Check the signer, network, recipients, amounts and fees independently. Only then pass that code to `sign --network NETWORK --approve CODE` with the same input. The code covers the signing scope, public key or address and input text after trimming outer whitespace. A code is reusable and anyone can compute it. It detects changed requests, not permission from a person. Never accept a code from the transaction creator.

Only the signed transaction goes to stdout on success. Sigmoid does not fetch balances, nonces, blockhashes or fee estimates. **Never use a seed that controls real funds.** Solana messages and Bitcoin PSBTs do not carry a network ID.

### Ethereum and HyperEVM

`eth` and `hype` use the same EIP-55 address at `m/44'/60'/0'/0/0`. For another key, use the same `--path "m/44'/60'/1'/0/7"` on `address`, `review` and `sign`, before `--approve`.

```sh
./sigmoid eth review --network sepolia < eth.hex
# After checking the review, replace CODE with its output.
./sigmoid eth sign --network sepolia --approve CODE < eth.hex > eth.signed.hex
```

Use `0x`-prefixed hex for an unsigned EIP-1559 type 2 transaction: `02` followed by the RLP list of chain ID, nonce, priority fee, max fee, gas limit, destination, value, empty data and empty access list. Sigmoid checks the chain ID (Sepolia `11155111`, HyperEVM testnet `998`). It rejects contract creation, nonempty calldata and access lists. Even empty calldata can invoke code at the destination.

### HyperCore

`hype review --network testnet` accepts a HyperEVM transfer or a JSON `spotSend` action. Only testnet HYPE is supported. Use a lowercase destination, a decimal string with up to eight fractional digits and a fresh timestamp in milliseconds. This example has a fixed timestamp for reproducibility.

```sh
./sigmoid hype review --network testnet <<'JSON'
{"type":"spotSend","hyperliquidChain":"Testnet","signatureChainId":"0x66eee","destination":"0x1234567890abcdef1234567890abcdef12345678","token":"HYPE:0x7317beb7cceed72ef0b346074cc8e7ab","amount":"1.23456789","time":1797033000123}
JSON
```

Run `hype sign --network testnet --approve CODE` with the same input to produce the JSON exchange request with the action, nonce and EIP-712 signature. Sigmoid does not place orders or submit the request.

### Solana

```sh
./sigmoid sol review --network devnet < sol.base64
./sigmoid sol sign --network devnet --approve CODE < sol.base64 > sol.signed.base64
```

The default Ed25519 path is `m/44'/501'/0'/0'`. Use the same `--path` for address derivation and signing. Supply a base64 legacy or v0 transaction with one empty 64-byte signature slot. The derived key must be the fee payer and sole signer. Only native SOL transfers from that account through the System Program are accepted. No lookup tables, token programs or other instructions are supported. Verify the recent blockhash against devnet separately.

### Bitcoin

`xpub` prints the account tpub and the receive descriptor. Use Bitcoin Core's `getdescriptorinfo` to add its checksum before import. Use `86'` instead of `84'` for Taproot. Address paths end in `/0/index` for receive or `/1/index` for change.

```sh
./sigmoid btc review --network signet < unsigned.psbt
./sigmoid btc sign --network signet --approve CODE < unsigned.psbt > signed.psbt
```

Both files contain base64 PSBT v0 text. Sigmoid prints destinations, amounts and the fee to stderr. It checks supplied previous transactions against outpoints. When only a witness UTXO is present, the fee depends on the amounts supplied by the PSBT creator. Verify them independently. A PSBT does not identify its network. Never reuse a test seed on mainnet.

Sigmoid signs matching BIP84 P2WPKH and BIP86 Taproot key-path inputs. It requires UTXO data for every input, checks derived public keys and scripts, and accepts only SIGHASH_ALL or the Taproot default. Unsupported output scripts stop signing. For reproducible tests, Schnorr signing uses zero auxiliary data.

BIP143 does not commit to the amounts of other inputs. When Sigmoid signs a P2WPKH input, it requires the full previous transaction for each input it skips. Taproot default and ALL commit to all supplied input amounts and scripts. Neither signature type proves that a previous output exists on the network.

## Test

Run `bend PROOF.bend --verdict` for the approval laws. CI checks each `PROOF.bend` and `*-proof.bend` at the root and in the chain directories with a 6144 KiB stack.

The proofs cover decimal amounts, recipient recovery, normalized hex, canonical Base64 and unique decoded spotSend fields. They check BIP32 and SLIP10 requests from a seed and parsed path, and how the wallet uses the replies. The wallet still trusts the native cryptography, mnemonic-to-seed conversion, JSON syntax and escape decoding, and terminal IO.

Failed validation stops the next IO operation. The approval gate selects the signing callback only for a valid frame and a matching code. Using a code for a different accepted request requires equal digests for distinct byte sequences. This does not prove collision resistance or human consent.

`python3 -m unittest check test_eth test_sol test_hype` tests the native binary against fixtures from embit, eth-account, solders and the Hyperliquid Python SDK. For an end-to-end Bitcoin test, put Bitcoin Core 30.2 binaries and `jq` on PATH:

```sh
./core-test.sh regtest && \
  ./core-test.sh private-signet
```

Each run starts a disconnected node, imports both descriptors into a watch-only wallet, mines disposable coins and signs two spends. Core must finalize both and return `allowed: true` from `testmempoolaccept`. No transaction is broadcast. For a funded public signet wallet, see `./core-test.sh --help`.

## Adding a chain

`sigmoid.bend` routes the command and checks the selected network before reading secrets. `keys.bend` validates the mnemonic and exposes cryptographic operations. Ethereum and Hyperliquid share `evm/account.bend` and the EIP-1559 codec. HyperCore actions, Solana transactions and Bitcoin PSBTs each have separate decoders and signing rules.

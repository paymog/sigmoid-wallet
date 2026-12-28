# Sigmoid

Sigmoid is a multichain command-line wallet written in Bend. You can track balances, prepare payments and check settlement on an online machine while keeping your signing keys offline.

## How a payment works

1. **Online · `sigmoid-wallet`** stores public profiles and payment plans in SQLite. Sync with a local node or proxy, check available funds and prepare an unsigned request. Transfer the request to the offline machine.
2. **Offline · `sigmoid`** derives the key from your English BIP39 phrase and optional passphrase. Run `review`, check the details against an independent source, then `sign` the same request with the approval code. Transfer only the signed result back.
3. **Online · `sigmoid-wallet`** checks the result against the saved plan. For Bitcoin, run `preflight` and then `broadcast`. For other chains, use `evm-submit`, `sol-submit` or `hyper-submit`. Check status separately. A submission reply does not establish settlement.

You can also use the signer alone with a supported request from another tool. The signer never contacts a node. The online build excludes the signing code. **Keep the mnemonic off the online machine.** The offline host can read the mnemonic and private keys in memory. Hidden input only prevents terminal echo. Never enter a hardware wallet's recovery phrase into Sigmoid.

[Build the CLIs](#build-and-try-it) · [Set up profiles](#named-watch-only-profiles) · [Review and sign](#signing) · [Run the checks](#test)

## Supported payments

| Network | What you can send | What the online wallet checks and tracks |
| --- | --- | --- |
| [Bitcoin](#bitcoin) | BTC from BIP84 SegWit or BIP86 Taproot accounts via PSBT v0 | Receive and change descriptors, address discovery, UTXOs, coin selection and freezes, fee caps, mempool acceptance, replacements (RBF), child fee bumps (CPFP), confirmations and reorganizations |
| [Ethereum and HyperEVM](#ethereum-and-hyperevm-payments) | Native ETH or HYPE and ERC-20 `transfer` | Chain ID and trusted block, balances, recent history, nonce, gas budget, simulation, recovered sender and receipts |
| [Solana](#solana-payments) | Native SOL and classic SPL `TransferChecked` | Cluster genesis, finalized balances and signatures, blockhash expiry, fee cap, simulation, token mint, decimals and account owners |
| [HyperCore](#hypercore-spot-payments) | HYPE `spotSend` | Available spot balance after holds, token ID, nonce, signed action and matching ledger transfer |

**Recovery:** Keep the phrase, passphrase, network and derivation paths offline. For Bitcoin, also save the account fingerprint, scan birthday, gap limit and next unused receive and change indices. [Restore the descriptors and rescan](#bitcoin-recovery) before issuing new addresses. For other networks, import a public profile, sync again and add tracked tokens again. A chain scan cannot recover local plan names, reservations or unused addresses. Protect the database backup: it links your accounts and can contain signed payments.

## Backend capabilities

Use [capabilities.json](capabilities.json) version 1 from the verified release. Match the chain, kind and network before offering an operation. Use `cli-view` for [read-only JSON results](#read-wallet-results-as-json). Only `cli-signer` signs. The [agent interface](#read-saved-data-with-a-local-agent) is read-only by default. Show simulation, signing, submission and confirmation separately.

Operations name `sigmoid-wallet` commands. For account chains, preparation also exports the request. Submission reads the signed return and can send it. Recovery needs a public profile before sync. Read `limits` and the [verification matrix](VERIFICATION.md) before displaying a safety claim. A proof covers only the cited decision and its premises.

## How it compares

### Features at a glance

✅ = built in. ❌ = not built in. This compares the wallets themselves, without third-party plugins or connected apps. Hardware support means the wallet can use a signing device on at least one network.

| Capability | Sigmoid | [Electrum](https://electrum.org/) | [Sparrow](https://sparrowwallet.com/features) | [MetaMask](https://support.metamask.io/configure/networks/bitcoin) | [Phantom](https://help.phantom.com/articles/supported-networks-chains-in-phantom-41372840389651) |
| --- | :---: | :---: | :---: | :---: | :---: |
| Send Bitcoin | ✅ | ✅ | ✅ | ✅ | ✅ |
| Send ETH on Ethereum | ✅ | ❌ | ❌ | ✅ | ✅ |
| Send SOL on Solana | ✅ | ❌ | ❌ | ✅ | ✅ |
| Review and sign BTC, ETH and SOL offline with one CLI | ✅ | ❌ | ❌ | ❌ | ❌ |
| Sign Bitcoin PSBTs offline without a hardware wallet | ✅ | ✅ | ✅ | ❌ | ❌ |
| Connect a hardware wallet | ❌ | ✅ | ✅ | ✅ | ✅ |
| Use a graphical interface | ❌ | ✅ | ✅ | ✅ | ✅ |
| Swap tokens across networks in the wallet | ❌ | ❌ | ❌ | ✅ | ✅ |

[Electrum](https://electrum.readthedocs.io/en/latest/coldstorage.html) and Sigmoid both support separate online and offline computers. The multichain CLI row requires the same offline workflow for all three assets. The swap row covers [MetaMask Swaps](https://support.metamask.io/trade/swap/user-guide-swaps) and [Phantom swaps](https://help.phantom.com/articles/swap-crypto-in-phantom-5985106844435), not every pair of networks.

### When to choose Sigmoid

| Decision | Sigmoid is a better fit when… | Choose another tool when… |
| --- | --- | --- |
| One wallet or a Bitcoin specialist? | You want the same offline `review` and `sign` steps for Bitcoin, Ethereum, Solana and Hyperliquid. | You mainly use Bitcoin and want to select coins visually or manage hardware keys in **Sparrow**. |
| How will you check a payment? | You want to inspect the [machine-checked rules](#what-the-proofs-cover) that bind a payment to the bytes you sign. | You don't trust the computer displaying the payment. Use **Ledger** or **Trezor** to check supported transactions on a separate device. |
| How much can the signer do? | You want the EVM signer to refuse arbitrary contract calls, even if the online machine requests one. | You need to call a contract or deploy one with **Foundry Cast**, or connect to a dapp with **MetaMask**. |
| How long can signing take? | One SOL or classic SPL payment can wait for offline approval while its durable nonce stays unused. | You need to create or manage the nonce account. Use the **Solana CLI**. |
| Who runs the infrastructure? | You already run a node or local proxy and want to keep public profiles and payment plans in your own SQLite database. | You want a ready-to-use portfolio view and in-app swaps without managing a node or moving files. Consider **Exodus**. |

### Workflows and sources

These examples compare specific workflows. They do not rank wallet security. Sigmoid has a macOS app. The app exchanges files with signing devices. The separate `sigmoid-connect` command connects to applications.

| If you need… | Other tools | How Sigmoid differs |
| --- | --- | --- |
| Bitcoin cold storage | [Electrum](https://electrum.readthedocs.io/en/latest/coldstorage.html) pairs a watching-only wallet with an offline signer. [Sparrow](https://sparrowwallet.com/features) offers desktop coin control, PSBTs and hardware keystores. | Sigmoid uses separate CLIs. You select or freeze outpoints by ID and restore from descriptors and scan parameters. |
| Bitcoin node and wallet RPCs | [Bitcoin Core](https://github.com/bitcoin/bitcoin/blob/master/doc/psbt.md) can fund, process and finalize PSBTs. | Sigmoid uses Core for chain data, finalization and mempool checks. It selects inputs, builds the PSBT and checks the returned payment against its own plan. |
| Browser and mobile wallet workflows | [MetaMask](https://support.metamask.io/more-web3/wallets/how-to-connect-a-trezor-or-ledger-hardware-wallet) and [Phantom](https://help.phantom.com/articles/use-a-ledger-wallet-with-the-phantom-browser-extension-4406388670483) can connect to hardware wallets. [Rabby](https://support.rabby.io/en/articles/14134009-why-do-i-see-the-simulation-failed-error) simulates transactions before signing. [Exodus](https://www.exodus.com/support/en/articles/8598630-how-do-i-swap-crypto-in-exodus-swap) offers in-app swaps through third parties. | Sigmoid simulates supported EVM and Solana payments online. Offline review checks the request itself. It cannot predict contract behavior. The CLI supports single-pool swaps on Ethereum mainnet. |
| A dedicated signing device | [Ledger](https://www.ledger.com/blog/clear-sign-your-worries-away) and [Trezor](https://trezor.io/learn/a/send-crypto-in-trezor-suite) let you check transactions on a device screen. [COLDCARD](https://coldcard.com/docs/ready-to-sign) signs Bitcoin PSBTs from an external wallet. | Sigmoid relies on the offline computer for both display and signing. Its proofs do not protect against a compromised computer. |
| General chain tooling | [Foundry Cast](https://www.getfoundry.sh/reference/cast/send) can call contract functions or deploy bytecode. The [Solana CLI](https://solana.com/developers/guides/advanced/introduction-to-durable-nonces) manages nonce accounts and prepares durable transfers. | Sigmoid limits EVM calldata to ERC-20 transfers, exact approvals and single-pool Uniswap v3 swaps. The command line can prepare, simulate and submit one durable SOL or classic SPL transfer from a registered nonce account. |

## What the proofs cover

+See the [verification matrix](VERIFICATION.md) for each payment mode, its proof limits and the checks that still depend on tests or external data.

Bend checks laws over arbitrary inputs and sequences of operations. For example, the Bitcoin input policy must reject a frozen input **and** accept every permitted input list. A function that always refuses would fail the second law.

| Property | Machine-checked claim |
| --- | --- |
| Bitcoin address allocation | After a [reservation](wallet/cursor-proof.bend), later branch advances keep the cursor above the issued index. Restoring saved cursors cannot lower the recovery floor. |
| Bitcoin spending | The [input policy](wallet/control-proof.bend) checks every outpoint against freezes and an optional allowlist. [Preflight](wallet/preflight-proof.bend) matches exactly when the two non-witness transaction serializations agree. |
| EVM authorization | The [authorization check](wallet/evm-auth-proof.bend) requires the expected recovered sender and exact signed packet. The [ERC-20 review](evm/token-proof.bend) agrees with the canonical transfer fields. |
| Solana authorization | The [SPL review](sol/token-proof.bend) agrees with the serialized account keys, amount and decimals. The [returned transaction check](sol/returned-proof.bend) binds the message to the saved bytes. |
| HyperCore signing | For every [accepted spotSend request](hype/policy-proof.bend), the policy checks the destination and HYPE amount of the action encoded for signing on the selected network. This assumes the JSON parser reads the fields correctly. |
| HyperCore retries | Across any [sequence of status and submit commands](hype/attempt-proof.bend), the decision to post occurs once if submission was requested, otherwise never. This does not guarantee delivery. |

These laws cover specific functions, not the entire wallet. They assume inputs such as the recovered sender or derived token address are correct. Native cryptography, terminal input, SQLite persistence, node replies and contract execution remain outside those proofs. [Integration tests](#test) exercise those boundaries with independent libraries and disposable nodes.

## Build and try it

### Verify a release offline

Use a trusted checkout of this repository for `release/verify.py` and
`release/trusted_root.json`. Take the expected tag and full commit SHA from an
independently trusted source. Do not use the downloaded manifest to choose them.
Install Cosign 3.1.7 before disconnecting. The Linux x86-64 binary's SHA-256 is
`51c91de4d1a42872db0067b48518175e8cb08f6c1d53c21bdc8cb1c552f53afe`.

Transfer `sigmoid`, `sigmoid-wallet`, `sigmoid-view`, `sigmoid-mcp`, `sigmoid-connect`, their five `.json` manifests,
`capabilities.json`, `provenance.json` and `provenance.sigstore.json` to a new directory named
`download`. Set `TAG` and `REVISION` to the expected values. Run
`python3 release/verify.py download "$TAG" "$REVISION"` before making any
binary executable. Stop on any error. The signed provenance binds the nine
SHA-256 checksums to the source revision and tag. The bundled proof and pinned
Sigstore root verify the GitHub issuer, release workflow on main, manual trigger
and commit without a network connection. An outdated root requires a reviewed
trust update, not a verification bypass.

Maintainers dispatch **Publish verified Linux binaries** on `main` with an
existing `vMAJOR.MINOR.PATCH` tag at the tested commit. The release environment
requires manual approval. Check the tag and commit before approving. Only that
job requests an OIDC signing identity. Pull requests test a disposable CA.

### Build from source

To reproduce the Linux x86-64 binaries, check out the exact revision on a clean
Linux x86-64 host with AVX, Docker, Python 3.12, Git, curl and tar. From the
repository root, run `python3 -m release.reproduce dist` with a new output path.
The command downloads and checks the pinned inputs twice. It compiles in fresh
containers without network access and compares all five binaries and their JSON
manifests in `dist/first` and `dist/second`. On mismatch, inspect the reported
byte offset and digests. This comparison does not cover other targets or the
shared libraries loaded at runtime.

Use Bend 2.0.40, OpenSSL 3 with `KECCAK-256` (tested on 3.6.5), libsecp256k1 with Schnorr and recovery support, and libsodium for Ed25519. To override library discovery, set `BEND_LIBCRYPTO`, `BEND_LIBSECP256K1` or `BEND_LIBSODIUM` to a shared library path.

The online wallet also uses SQLite 3.38 or newer with JSON support and `/usr/bin/curl`. Build each CLI on its own machine. Start with the offline signer:

```sh
bend sigmoid.bend -o sigmoid && \
  ./sigmoid --help
```

The offline `sigmoid` CLI reads the mnemonic and optional BIP39 passphrase from the controlling terminal without echo. Each line must fit in 512 UTF-8 bytes. Press Enter at the passphrase prompt if you have none. A different passphrase derives different accounts. Check a known receive address before signing. Standard input remains available for the unsigned request.

For the test networks below, use a disposable phrase. Never fund an address derived from a public example.

```sh
./sigmoid eth address --network sepolia && \
  ./sigmoid sol address --network devnet && \
  ./sigmoid hype address --network testnet && \
  ./sigmoid btc xpub --network signet --path "m/84'/1'/0'" && \
  ./sigmoid btc address --network signet --path "m/84'/1'/0'/0/0"
```

## Inspect a public address

Build `sigmoid-wallet` on the online machine. `inspect` takes a public address from `sigmoid <chain> address`. It needs no database or secret input.

```sh
bend wallet.bend -o sigmoid-wallet && \
  ./sigmoid-wallet inspect eth --network sepolia 0x9858EfFD232B4033E47d90003D41EC34EcaEda94
```

The first line shows the chain, selected network, address type and address. The second is the Bitcoin scriptPubKey (P2WPKH or P2TR), Solana public key or EVM address bytes in hex. EVM inspection checks the hex format, not EIP-55 casing. EVM and Solana addresses do not identify a network. Inspection does not check ownership, balances or on-chain activity.

## Named watch-only profiles

Use `--db FILE` to store public addresses and their derivation paths in SQLite. Use a private directory: anyone with this file can link your addresses. The public CLI does not derive the address from a seed. Compare it and its path with the offline signer.

```sh
./sigmoid-wallet --db public.db create savings eth --network sepolia 0x9858EfFD232B4033E47d90003D41EC34EcaEda94 --path "m/44'/60'/0'/0/0" && \
  ./sigmoid-wallet --db public.db select savings eth --network sepolia && \
  ./sigmoid-wallet --db public.db list
```

`create` prints a portable `v1:chain:network:address:path` record. Use `./sigmoid-wallet --db other.db import savings "$RECORD"` to import that record under a new name. `list` marks the selected profile for each chain and network with `*`. Names are unique within a database. Use only public records, never a phrase or private key.

### Read wallet results as JSON

Build the reader with `bend view.bend -o sigmoid-view`. It requires SQLite 3.38 or newer with JSON support. Plan export and review use OpenSSL 3 for SHA-256. SPL review also uses libsodium to check token accounts. Use `sigmoid-view --db FILE COMMAND ...` with an existing public wallet database. The reader sets SQLite to query-only mode. It cannot sign, contact a node or submit a payment. It prints one JSON document and a final LF on stdout. `sigmoid-view --help` returns `result.usage` and `result.commands`.

An empty list returns `{"version":1,"ok":true,"command":"list","result":{"profiles":[]}}`. Failure exits nonzero and returns an error, for example `{"version":1,"ok":false,"command":"balance","error":{"code":"no_snapshot","message":"No synced snapshot for savings. Run sync first"}}`. The command is empty when absent or unsafe to repeat.

Check `code`, not `message`. `not_found` means no matching profile or other requested record. `no_snapshot` means the profile has no saved snapshot for this command. `no_plan` means the plan name is unknown. `usage` means invalid arguments, `unsupported` means the command is not available, and `storage` means a file, schema or data error.

Version 1 may gain error codes and fields. Clients must treat an unknown code as a failure and show the message. A changed or removed field requires a new version.
Release v0.1.0 returned `not_found` for both `no_snapshot` and `no_plan`.

| Command | Fields in `result` |
| --- | --- |
| `list` | `profiles` in name order. Each has `name`, `chain`, `network`, `address`, `path`, `selected` and the native `asset` (HyperEVM for `hype`). No snapshot is read. |
| `addresses NAME` | Bitcoin `addresses`, newest first. Each entry has a zero-based `index` as a decimal string and an `address`. Older wallets saved only a counter. Each earlier index has a `null` address and may include an index skipped during discovery or recovery. |
| All snapshot commands | `name`, `chain`, `network`, policy `asset`, `refreshed_at`, `observation`, `complete` and `reason`. `refreshed_at` is the local time of the last successful refresh in Unix seconds, or `null` for an older snapshot with no saved time. An unknown observation is `null`. The reason is `null` for complete history. |
| `balance NAME` | Bitcoin `spendable` in satoshis. Bitcoin observations give the checkpoint `hash`. Coverage is for the synced descriptor scan, with its birthday and gap limit. |
| `history NAME`, `utxos NAME` | Bitcoin `outputs`: `txid`, `vout`, `sats`, `address`, `depth`, `state` and nullable `spender`. `utxos` excludes spent outputs. If the database has transaction tracking, `history` also lists `unsettled` tracked transactions without confirmations. Each has the fields of `status` below. A transaction can also have an output. Do not add these records to the balance. |
| `status NAME TXID` | Bitcoin `txid`, `state`, `depth`, `in_pool` and nullable `rival`. |
| `reconcile PLAN` | Bitcoin or SOL rows checked against one saved transaction, with `total`, `fee` and `cap` in satoshis or lamports. ETH and HYPE rows checked against separate plans, with nonces, saved states and totals in wei. |
| `evm-show NAME` | `balance` and `base_fee` in wei, `pending_nonce`, `genesis`, observation `height` and `hash`, and top-level `history` with `height`, `txid`, `sender`, nullable `recipient` and `wei`. |
| `sol-show NAME` | `balance` in lamports, the balance `slot` (`null` for an older snapshot), observation `blockhash` and `last_valid_height`, and signature `history` with `slot`, `signature` and `status`. |
| `sol-nonce-show NAME ID` | `id`, `account`, `payer`, `authority`, finalized `slot` and the last observation (`nonce`, `lamports_per_signature`). |
| `evm-token-show NAME ID`, `sol-token-show NAME ID` | `id`, `balance` and nullable `decimals`. ERC-20 adds `contract`, `genesis` and observation `hash`. SPL adds `mint`, `account` and the token balance `slot` (`null` for an older snapshot). Neither records token history. |
| `tokens NAME` | `tokens` lists all saved token snapshots for the account in local ID order. Each has the fields of its token command above, including its policy `asset`. An account without tokens returns an empty array. |
| `evm-allowances NAME` | `allowances` lists only the spenders you asked about. Each row gives the token ID, asset, network, genesis or anchor, contract, owner, spender, `amount` in base units as a decimal string, `unlimited`, `observation`, `refreshed_at` and `stale`. `complete` is always false. |
| `hyper-show NAME` | `available`, `escrow` (held until the account is activated, never part of `available`) and transfer `history` with `time` in milliseconds, `hash`, `sender`, `destination` and `amount`. Units are 10^-8 HYPE. Transfer times come from the node, not the wallet clock. |
| `plan NAME` | Saved payment `name`, `identity`, `chain`, `network`, `profile`, `address`, `state`, `submitted`, `confirmed`, `payload` and `signer`. |
| `preview NAME` | Current plan `identity`, `binding`, `report`, `at`, `synced` and `observation`. |
| `plans ACCOUNT` | `plans` lists unsigned plan names for this account. |
| `payments ACCOUNT` | `plans` lists all saved plan names for this account. `rows` gives the corresponding `outcome` results in the same order, from one database snapshot. If a plan cannot be read, its row contains only `name` and `error` (text). An unknown account fails the request. |
| `outcome PLAN` | `identity`, `name`, `profile`, `chain`, `network`, `outcome`, `detail`, `txid` (empty if unavailable), `related` plans with their `name`, `kind` and `outcome`, and `actions`. `checked_at` is the wallet time of the last successful status check in Unix seconds as a string, or `null` if unknown. The reader does not contact the network. |
| `review PLAN` | The plan identity, account, network and state. `outputs` gives each recipient or change address, asset and base units. An allowance change has no outputs. Its `allowance` gives the asset, spender, target in base units, nonce, gas limit (`gas`), priority fee and maximum price (`priority` and `price` in wei per gas). `fee.amount` gives the exact fee or upper bound. On Base, `fee.kind` is `execution_maximum`, the cap covers execution only and `baseFeeEstimate` lists the estimates in wei. `fee.cap` gives the chosen total limit as a decimal string in satoshis, wei or lamports, or `null` if not saved. `checks` gives each result and its basis. |

`evm-preview` and `sol-preview` print the report and save it in the public database. Each preview replaces the previous report for that plan. If the database changes during simulation or the save fails, the wallet still prints the report. It writes an error to stderr and exits nonzero.

Use `sigmoid-view --db public.db preview rent` to read the saved report without contacting a node. Only `binding: current` includes a report and the wallet time `at` in Unix seconds. `none` means no preview is available. `mismatch` means the plan identity or name differs, or the report is invalid. In both cases `report` and `at` are null and `observation` is `none`.

`current` does not mean fresh or successful. Check `report.status` and `report.missing`. On EVM, `observation` is `same` or `changed` when the wallet can compare the simulated block hash with the last synced account hash (`synced.id`). On Solana, `synced.id` is the saved SOL balance slot. For SPL it is the earlier of the SOL and source token balance slots. `observation` is `stale` if the simulation used a later slot, or `fresh` if it used the same or an earlier slot. A missing comparison point gives `unknown`. Neither a matching block nor the wallet clock proves what will happen when you send the payment.

Quantities in `result` are decimal strings. The nested preview report uses numbers for its version and known asset precision. Amounts use base units. Coverage describes the saved history, not freshness. Use the [policy identifiers](#review-and-sign-under-a-policy), not the local token alias, to identify an asset.

### Pair with an application over WalletConnect

Only `sigmoid-connect` contacts a relay, and only when you run it. It needs SQLite 3.38 or newer, OpenSSL 3, libsodium and libsecp256k1 for votes. **The pairing URI is a secret.** Pipe it from a trusted source. Never put it on the command line. Keep the session file in a private directory, separate from the wallet. It contains unencrypted keys and must have mode `0600`.

```sh
./sigmoid-connect sessions.db --relay "$RELAY" pair < private-uri
./sigmoid-connect sessions.db --relay "$RELAY" approve 1 public.db alice eth_sendTransaction
./sigmoid-connect sessions.db list
./sigmoid-connect sessions.db --relay "$RELAY" listen 1 10
./sigmoid-connect sessions.db requests
```

Use `wss://HOST[:PORT]`, or `ws://127.0.0.1:PORT` for a local test. Add `--project ID` after the relay if needed. Tests use a local relay, not the public service.

Read the proposal before approving its number. The application's name, URL and icon are unverified. To decline, use `reject 1` instead of `approve`. Approval shares one EVM profile's network and account. Choose `eth_sendTransaction`, `eth_signTypedData_v4` or both separated by a comma. Required permissions outside that choice cause rejection. The default expiry is one day. To change it, append an absolute Unix time in seconds, at most seven days ahead.

`listen` waits 1 to 15 seconds for a request or disconnect. `pair` and `listen` each check up to 32 messages, report how many they skipped and stop at the first relevant one. `listen` saves a supported request once in the private session file. It does not reserve funds, sign or reply to the application. Relay receipts are not answers.

Check the application claim, account, network, destination and amount in `requests`. For a payment, sync the profile with `evm-sync` and refresh the token with `evm-token` if needed. Only native sends, ERC-20 transfers and exact approvals are supported. Revoke an existing allowance with zero before granting another. Unlimited approvals are refused.

```sh
./sigmoid-connect sessions.db prepare 1 123 public.db 8545 0x77359400 0x6fc23ac00 0xaa87bee538000
```

Replace `1 123` with the session and request numbers. After the wallet file, give the local node port, priority fee and maximum fee in wei per gas, and total gas budget in wei. Use hex quantities. The wallet ignores the application's fees, gas and nonce. It saves one unsigned plan and reserves its nonce. Repeating the command returns that plan. Export it with `sigmoid-view --db public.db plan PLAN` and review the payload offline as usual.

For `eth_signTypedData_v4`, only Governor ballots are supported. Verify the governor independently. Supply its address and a new file name, then transfer that private file to the offline signer. Use the same verified governor and the correct network for `sigmoid vote review`.

```sh
./sigmoid-connect sessions.db prepare 1 456 public.db --governor "$GOVERNOR" ballot.json
./sigmoid vote review --network eth:sepolia --governor "$GOVERNOR" < ballot.json
```

Neither command sends an answer. Applications often allow only five minutes. Check the expiry with `requests`. Sigmoid does not send an answer after the request or session expires, after you revoke the session or after `listen` records a disconnect.

Choose one response for each request:

```sh
./sigmoid-connect sessions.db --relay "$RELAY" answer 1 123 public.db
./sigmoid-connect sessions.db --relay "$RELAY" vote 1 456 signature.txt
./sigmoid-connect sessions.db --relay "$RELAY" refuse 1 789
```

- Use `answer` only after signing offline and submitting with `sigmoid-wallet evm-submit`. It returns the saved transaction hash. It never submits a payment. If submission is uncertain, check `evm-status` first.
- For `vote`, save the output of `sigmoid vote sign` in `signature.txt`. Sigmoid checks the signature against the saved ballot and session account. Anyone with the signature can submit the vote.
- Use `refuse` to tell the application you declined. This does not cancel a payment.

Sigmoid shows the saved request and exact reply and saves the encrypted answer before connecting. You cannot change it. If the connection breaks, delivery is unknown. Run `sigmoid-connect sessions.db --relay "$RELAY" resend 1 123` to send only the same bytes. A relay confirmation stops retries but does not prove that the application received the answer.

To close the session, run `sigmoid-connect sessions.db --relay "$RELAY" revoke 1`. Revocation takes effect locally even if the relay fails to deliver the notice. It does not cancel a saved plan.

### Read saved data with a local agent

**The agent sees balances and addresses of the allowed profiles.** Give access only to a client you trust. Build the server with `bend mcp.bend -o sigmoid-mcp`. It needs the wallet's libraries and `/usr/bin/curl` for node access. In the client's MCP configuration, use absolute paths and repeat `--profile NAME` for each profile you want to share.

```json
{
  "mcpServers": {
    "sigmoid": {
      "command": "/usr/local/bin/sigmoid-mcp",
      "args": ["/home/me/public.db", "--profile", "alice"]
    }
  }
}
```

The server uses [MCP 2025-11-25](https://modelcontextprotocol.io/specification/2025-11-25/basic/lifecycle) over standard input and output. `profiles` lists the allowed accounts. `balance` and `history` read the saved Bitcoin or account snapshot (HyperCore spot for HYPE). `addresses` lists saved Bitcoin receive addresses. `status` takes a profile and plan name and returns the saved outcome, including `checked_at` in Unix seconds or `null` if unknown. These tools never contact a node. Each tool returns [version 1 JSON](#read-wallet-results-as-json). Requests are limited to 8 KiB per line and replies to 64 KiB. Use the reader directly for larger results.

To allow previews, add `--node NAME PORT` for a shared profile, or `--bitcoin-node NAME PORT COOKIE` for Bitcoin Core. Only grant a trusted service on `127.0.0.1`. The agent can then disclose proposed recipients and amounts to that service. It cannot choose a node, sign or send. The server runs the wallet checks on a temporary copy and discards it. Nothing is reserved or saved in your wallet.

`simulate_plan` takes `profile` and `plan` for a saved EVM or Solana payment. `preview_payment` takes `profile`, `kind`, `to` and `amount`. Use decimal strings in base units, without leading zeros, signs or decimal points. Include these fields for the selected `kind`:

| Kind | Amount | Other fields |
| --- | --- | --- |
| `bitcoin` | satoshis | `rate` in sat/vB and `fee_cap` in satoshis |
| `evm`, `erc20` | wei or token units | `priority` and `max_fee_per_gas` in wei per gas, `gas_budget` in wei, and `asset` for ERC-20 |
| `sol`, `spl` | lamports or token units | `fee_cap` in lamports and `asset` for SPL. To set a priority fee, include both `compute_unit_limit` and `compute_unit_price` (micro-lamports per unit). |
| `hypercore` | hundred-millionths of HYPE | None |

Use the saved token ID for `asset`. Solana uses the synced blockhash. Read `review` for outputs and fees. Base caps only execution; data, operator and total fees are estimates. Check `simulation.status`, `changes`, `missing` and `not_covered` before relying on a result. Bitcoin shows inputs, change and exact fee. Neither Bitcoin nor HyperCore has a simulation. A refusal sets `isError` and returns an error code and message. A preview does not check your offline signer's spending policy.

To let an agent reserve payments, add `--prepare NAME` **as well as** `--profile NAME` and a node grant for the same profile. Only `prepare_payment` can open the wallet for writing. All other tools open it read-only. Previews and simulations still run on a private copy.

`prepare_payment` takes the same fields as `preview_payment` plus `request`, a public ID of 1 to 64 ASCII letters, digits, underscores or hyphens. Do not start it with `xprv` or `tprv`. It saves an unsigned plan and returns the profile, plan name, saved state and public review, not signing data. Export the plan with `sigmoid-view --db DB plan PLAN` and check it on the offline signer.

Reuse the same request ID and fields after a timeout. Even after a restart or abandonment, the same profile and ID return the original plan and its current saved state without contacting the node. Changing the payment returns `intent_conflict`. Use a fresh ID only for a new payment. **An agent can tie up funds with new IDs.** You may need to abandon plans yourself where the chain allows it. The agent cannot approve, sign, submit, abandon or replace a payment.

### Open a wallet in the desktop app

The macOS app manages public accounts and sends payments you sign elsewhere. It cannot sign. To build it, use an Apple silicon Mac with macOS 15 or newer, Rust 1.100 or newer, Bend and the Xcode command line tools. The build downloads and checks OpenSSL, libsecp256k1 and libsodium, then links them into the helpers. You do not need Homebrew to run the app. The library overrides for the standalone CLIs do not apply. No signed release exists yet.

```sh
bash desktop/bundle.sh && \
  open desktop/target/Sigmoid.app
```

Choose **Open wallet**, or start `sigmoid-desktop --db FILE`. Open an existing public wallet. To start with an empty one, run `./sigmoid-wallet --db public.db list` in a private directory. Select an account to see its full address and path. **Make default** selects it for that chain and network only.

Choose **Add account** (Command-N). Never enter a recovery phrase or private key. Other programs can see command arguments. The app clears fields that look like secret material, but cannot recognize all secrets.

- **Address:** Choose the chain and network. Enter a name and public address. Check the path against the offline signer. Use Tab to move between fields and Enter on **Save account**. The same address can be valid on more than one network.
- **Bitcoin descriptors:** Enter both [descriptors](#bitcoin), the local Bitcoin Core port and, for a single hardware account, the first address shown on the device. Choose the cookie file in the file picker. Use Command-Shift-Period to show hidden files. Only the wallet helper reads the cookie. Compare all key fingerprints with the offline signer or device before import. For sorted multisig, leave the device address blank. After import, compare the first receive address with the signer or device. These comparisons are your responsibility. The address identifies the account. Do not use it as a fresh payment address.

The account shows saved data, not a live balance. Choose **View activity** and select a row for the full amounts and identifiers. Read the observation and history coverage separately. A complete scan does not mean that the balance is current. Bitcoin coverage depends on your birthday and gap. Ethereum and HyperEVM show only top-level transfers. HyperEVM can read the balance after the displayed block. Choose **HyperCore** or **HyperEVM** to see each balance separately. Escrow is not available to spend.

Choose **Sync** to update the selected network from a trusted local node or proxy. Settings last only while this wallet is open. For Ethereum and HyperEVM, verify the public block hash independently. Never paste a private key here. The app cannot distinguish it from a block hash. For Bitcoin, choose the cookie file, not its contents. Choose **Cancel sync** to stop the wallet helper. A rescan already running on Bitcoin Core can continue. If sync fails, the app marks the old snapshot **Not updated**. Use **Reload** to read the saved data again.

**Last checked** shows when the wallet saved each balance, in UTC. Older balances show **Refresh time unknown** until you refresh them. A failed refresh keeps the previous balance and time.

Sync does not refresh tokens. Choose **Refresh** under a saved token. Check the network, full contract or mint, and local port. For SPL, check the token account too. A failure marks that token's old balance until a successful refresh or until you close the wallet. To add a token, use `evm-token` or `sol-token`, then reload. If the decimals are unknown, the app shows only base units.

Sync the account before you refresh an ERC-20 token. Ethereum reads the latest block. If it differs from the account block, sync again and refresh the token at the same block before you pay. HyperEVM reads at or after the saved account block. Refreshing a token does not sync the account.

Choose **Receive**. Check the account, network and full address before you share it. **Copy address** and the QR code contain only the address. Tell the sender which network to use. HyperCore and HyperEVM share an address. Choose the correct side before you open **Receive**.

For Bitcoin, sync first to check for used addresses. **Receive** uses the same local port and cookie file as **Sync**. Only **Reserve new address** advances the wallet. Verify the result on your signing device. If the wallet has not checked for used addresses, the address may already be in use. If the reply is lost, the wallet may skip an address. This is harmless.

**Receive** lists reserved Bitcoin addresses, newest first, even after you reopen the wallet. Use **Copy address** beside the index you want. Older wallets did not save the address text. Opening the list does not reserve an address or check whether anyone has paid it. Choose **New address…** to prepare another reservation.

The app runs only its bundled `sigmoid-view` and `sigmoid-wallet` helpers. It uses no `PATH` lookup and passes an empty environment. Signed data goes to the wallet helper through standard input. It reads the account list again after account changes and the snapshot after sync.

### Compose a payment in the app

Sync the account. Choose **Pay** beside the saved balance, or **Pay** under a token with known decimals. Check the network, observation and token contract or mint. The balance can be stale. Enter a unique plan name, the local port, the recipient and the exact amount in the displayed unit. Set a maximum total fee.

- **Bitcoin:** Choose the Core cookie file. Enter the rate in sat/vB and the cap in satoshis. **Add recipient** adds another address and amount. By default the wallet selects inputs. **Use input** restricts it to the selected outputs. It can use a subset. Remove an input from the selection before you freeze it. **Freeze** and **Unfreeze** update the wallet immediately. Change goes to the next internal address if it is large enough. Otherwise the extra satoshis go to the fee only within your cap.
- **Ethereum and HyperEVM:** Enter the priority and maximum price in gwei per gas. Enter the total cap in ETH or HYPE, even for token transfers. **Deposit to HyperCore** credits the same address and requires a HYPE amount with at most eight significant fractional places.
- **Solana:** Enter the trusted public blockhash for the synced cluster. Set the cap in SOL. Include the cost of a new recipient token account if needed. For SPL, enter the recipient owner's address.
- **HyperCore:** Enter a spot HYPE amount and a zero fee cap.

Choose **Save plan** to open **Review**. To reopen a payment, choose **Payments** on the account. Saving the plan does not sign or send it. A plan can reserve funds or a nonce. If the reply is lost, check the plan by name before trying again.

If a saved payment is damaged, **Payments** shows its name and an error. You cannot open that payment. You can still open the others.

Compare every recipient and amount with your payment request. Check the full token contract or mint, not just its name. Check Bitcoin change on your signing device. The app checks the saved key origin and recipients. It does not derive the change address.

Compare the fee with the cap you chose. Each EVM speed-up or cancellation has its own cap. Review omits the cap for HyperCore spot transfers and older plans without one. A malformed cap stops review. A fee above the cap fails a wallet check and blocks export in the app. The cap is a local record, not part of the signed request or plan identity.

For Ethereum, HyperEVM and Solana, check the local port and choose **Simulate**. The node estimates balance changes. The fee is separate. A missing balance is unknown. A stale report refers to an older observation or a different plan. Choose **Check again** to read the saved data again. A failed check, failed simulation or plan mismatch blocks export. No simulation is a warning, not a refusal. If the node does not answer or the wallet cannot save the report, the app shows the error and keeps any previous report.

Solana slots usually advance in less than a second. Even a recent balance can be older than the simulation. This warning does not block export. Sync the SOL balance again. For SPL, also choose **Refresh** under the source token. Then choose **Check again**.

For exact conversion without a wallet or node, run `sigmoid-wallet units evm DECIMALS AMOUNT` for a hex quantity or `sigmoid-wallet units sol DECIMALS AMOUNT` for a decimal integer. For example, `sigmoid-wallet units sol 9 0.001` prints `1000000`. Excess decimal places are refused, not rounded.

### Exchange a saved plan

In **Review**, choose **Export for signing**. Take the file to your device or offline computer. For Bitcoin, the app checks the device data and saves a base64 PSBT. Compare the payment on the signer before you sign. On the offline computer, use the commands shown in the app. Give each command the file as standard input. Replace `CODE` with the review code and `FILE` with your enrolled descriptor file. Save the signing command's output in a new file.

Choose **Import signed file**. For Bitcoin, use base64 text or a binary PSBT. For multisig, select one or more files. The app lists each key fingerprint and shows who signed every input. Add more files as needed. A rejected file does not erase earlier signatures. Each file and the combined input must fit in 1 MiB after conversion. Choose **Save combined PSBT** when the signatures match. Keep your files. Importing a file does not send the payment.

### Send and check a payment

Choose **Send payment**. Check the plan name, identity, network, recipients, amounts, fee and simulation warning again. Use a trusted local port. For Bitcoin, choose the Core cookie file. Choose **Confirm payment** once. With the keyboard, press Tab to focus the button, then press Enter once. The app checks the plan and signatures again before it asks the wallet to send.

If the wallet records no attempt, the app keeps your signatures. Check the node and port before you confirm again. If the result is uncertain, **do not send again**. Choose **Payments**, **Status**, then **Refresh**. For Bitcoin, enter the same scan settings you use for sync. Opening a payment never sends it. The app does not poll or retry automatically.

**Last checked** shows the last successful status check in UTC, even after a restart. The wallet saves the time even if the status stays the same. A failed check keeps the previous status and time. Older payments show an unknown time until the next successful check.

- **Unsent** means the wallet has no recorded attempt. **Uncertain** means an attempt exists but the result is unknown. **Submitted** means the node accepted or saw the payment.
- **Confirmed** is not final. Bitcoin shows the confirmation count and EVM shows the block. A reorganization can remove a confirmation. **Finalized** requires Solana finality or a matching HyperCore ledger entry.
- **Failed** distinguishes rejection from failed execution. **Replaced** identifies the winner. For an **expired** Solana payment, choose **Prepare again**. Check the amount and fee. Enter a new name and trusted blockhash.

If **Retry** is available, use only the original signed file. Import it again after a restart. Check the payment and confirm the retry separately. HyperCore never retries.

**Speed up**, **Cancel payment** and **Bump fee** prepare competing payments. The original can still confirm first. A successful cancellation costs a fee. **Child fee** spends pending Bitcoin change. Each change requires a new name, review, export, signature and confirmation.

#### Check or revoke a token allowance

Under an Ethereum or HyperEVM token, choose **Allowances**. Only spenders you have checked appear. Enter the full spender address and choose **Check spender**. The app uses your sync port. A failed check leaves the saved amount and time visible. **Stale** means the block differs from the last account sync. Sync and check again. **Unlimited** means the maximum 256-bit amount.

Choose **Revoke** on a nonzero row. Enter a plan name and the same fees as for a token payment. Choose **Save plan**. Verify the network, contract, spender, old amount, new amount of zero, nonce and fees. Export the request, check it on the offline signer, then import the signed file and confirm. The spender can still use the old allowance until the change confirms. You can also review a grant prepared on the command line under **Payments**.

Choose **Status**, then **Refresh**. Check the allowance separately from the transaction. **Set** means the observed amount matched the request. **Different** means it did not. **Failed** means the transaction failed. **Unknown** means the allowance could not be verified. A cancellation competes with the pending change. It does not revoke an existing allowance.

#### Exchange files on the command line

For the CLI, use these commands separately. The reader and MCP do not accept signed files.

```text
sigmoid-view --db FILE plan NAME
sigmoid-wallet --db FILE cosigners 1 NAME IDENTITY PROFILE NETWORK
sigmoid-wallet --db FILE validate-return 1 NAME IDENTITY PROFILE NETWORK
sigmoid-wallet --db FILE submit-plan 1 NAME IDENTITY PROFILE NETWORK PORT [COOKIE]
```

1. Export the plan. Use its profile name, network and identity for each wallet call. A name must identify one plan across all chains. HyperCore requires one profile for the saved address and network. Export includes inactive plans. Offer signing only for `prepared`.
2. Transfer `payload` unchanged to the offline signer. It is a base64 PSBT, EVM hex, a base64 Solana transaction with an empty signature slot, or a HyperCore action as JSON text. Keep any `erc20:`, `approve:`, `swap:`, `vault:` or `spl:` prefix. Use `signer.review` and `signer.sign` as argument arrays, not shell commands. Supply the payload on stdin for both. Check the review on the offline computer. Replace the literal `CODE` there with the review code. For multisig, replace `FILE` with the local enrolled descriptor file and combine enough signatures before validation.
3. Give the signed result on stdin to `validate-return`. It checks the saved fields and signatures, including Bitcoin quorum. It does not contact a node or change the database. Validation is not approval to send.
4. Only after a person requests submission of this plan, give the same signed result to `submit-plan`. Supply the loopback port. Only Bitcoin requires the extra cookie file path. Submission runs the chain checks, including Bitcoin finalization and mempool preflight. Only prepared plans qualify for a first send. If `outcome` lists `retry`, append `--retry` to both `validate-return` and `submit-plan` for an explicit retry. The wallet requires the same signed transaction and checks eligibility again.

For Bitcoin multisig, `cosigners` reads one base64 PSBT per line. With empty input it lists the required signatures. Its version 1 result contains `identity`, `threshold`, `complete` and `cosigners`. Each entry has a `fingerprint`, an account `path` and a `signed` flag for all inputs. The app shows the path when two keys share a fingerprint. `complete` checks the threshold separately for each input. Different sets of cosigners can meet it.

`validate-return` and `submit-plan` use the version 1 envelope. Success returns `identity`, `state`, `txid` (empty when unavailable), `signed`, `submitted` and `confirmed`. `signed` means the local checks passed. `submitted` is `true` for node acceptance or observation, `false` for no recorded send or an explicit rejection, and `null` for an unresolved attempt. `confirmed` requires separate chain evidence. See [the capability inventory](capabilities.json) for each chain.

Refusals return an error envelope. A nonzero exit with empty stdout is a failure outside the contract. The outcome of a submission is then unknown to the caller. Read `plan NAME` again. Do not send again unless the saved state shows that nothing was sent. Check chain status for an unresolved attempt.

The identity is lowercase SHA-256 hex over UTF-8 text. Start with `sigmoid:1:`. For each of `chain`, `network`, `address` and `name` in order, prefix each character with `+` and end the field with `;`. Append the exact `payload` without a newline. For `vault:` only, append the vault address, asset address, preparation preview and `deposit` or `redeem` without separators. Use lowercase `0x` hex for each address (20 bytes) and the preview (32 bytes). State changes do not change the identity. It is not an approval code.

## Public test networks

Check the HTTPS endpoint directly before starting the forwarder. Compare `eth_chainId` with `0xaa36a7` for Sepolia and block zero with the [Geth Sepolia genesis hash](https://github.com/ethereum/go-ethereum/blob/master/params/config.go). For Solana devnet, compare `getGenesisHash` with `EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG`. For HyperCore, check `spotMeta` at `/info` on `https://api.hyperliquid-testnet.xyz`. HYPE must have ID `0x7317beb7cceed72ef0b346074cc8e7ab` and eight decimals.

Run one forwarder per verified endpoint on the online host. For example:

```sh
python3 tools/forward.py 8899 https://api.devnet.solana.com
```

Use that port for wallet commands. The forwarder accepts JSON POSTs on `127.0.0.1` at `/`, `/info` and `/exchange`. It verifies TLS, does not follow redirects and limits each body to 4 MiB. Any local process can use it. Stop it after use. Bitcoin signet requires a local Core node instead.

## Check a local Bitcoin Core node

```sh
./sigmoid-wallet btc check --network regtest --port 18443 --cookie "$HOME/.bitcoin/regtest/.cookie"
```

Use a trusted local Core node with cookie authentication. The client uses `/usr/bin/curl` on IPv4 loopback without proxies or redirects. It checks the chain name and genesis hash. Signet challenges share a genesis hash, so this does not identify a particular private signet. Each request allows 30 seconds and 64 KiB. Bitcoin history sync allows up to 4 MiB for `listsinceblock`. The check does not open a wallet or submit a transaction.

Use `btc fees` with the same connection flags and `--blocks 6` to request a six-block estimate. If Core has no estimate, supply `--rate 2` instead for an explicit 2 sat/vB. Sigmoid rounds estimates up to whole sat/vB, shows both policy minimums in sat/kvB and refuses rates below either. Core quotes must fit in 32-bit sat/kvB and use at most eight decimal places in BTC/kvB.

## Offline spending policies

An optional policy limits what the offline signer can sign. It checks the payment that the signer decodes, not labels, prices or fee estimates from the online wallet. It cannot guarantee contract behavior, account ownership or settlement. Trust the offline binary, operator, clock and state directory. Anyone who can change that directory or run a different signer with the seed can bypass these limits.

**One file per signer and network.** One address can have different limits on Ethereum and HyperCore. Once you enroll a signer, review and signing refuse networks without rules and requests without verified payment facts. A Bitcoin policy covers single-key and multisig requests from the same master public key on that network. A different derived address is a different signer. Enrollment does not protect every address from one seed.

**Use a separate mnemonic or account for a Solana test cluster.** A Solana message does not name its cluster. If one key had two policies, a request could select the less restrictive rules with `--network`. Enroll only one cluster per signer. Bitcoin test networks also share keys. Use a separate mnemonic for each Bitcoin test network. Bitcoin mainnet uses different child keys and can coexist with one test network. If old rules conflict, remove one of the two files the signer names. Keep the usage log.

### Enroll a signer

On the offline host, run [review](#signing) with a known request. Copy the exact `signer:` value, including letter case. If only a different spelling exists, the signer refuses and prints the spelling to enroll. Check the network. Save the following example as `my.rules` and replace the signer, recipients and limits.

```text
version 1
network btc:signet
signer 03d902f35f560e0470c63313c7369168d9d7df2d49bf295fd9fb7cb109ccee0494
fee 5000
currency -
fiat-payment -
fiat-fee -
approver -
asset btc:signet
action transfer
recipients any
payment 100000
daily 200000
second -
```

```sh
./sigmoid policy enroll my.rules
./sigmoid policy show SIGNER
```

Replace `SIGNER` with the copied value. Enrollment prints the SHA-256 digest of the exact file. `show` prints each enrolled file followed by its digest. Check both. Use `policy enroll my.rules --replace` to change only the network named in the file. This preserves the usage log. Review again after a change. Do not enroll or replace rules while signing.

If you have an old `policy/SIGNER.rules` file, run `./sigmoid policy enroll my.rules` with the exact original version 1 rules. The signer refuses requests until you do this. Enrollment installs the network file before it removes the old file. It keeps the existing usage log. Even `--replace` cannot migrate different rules.

### Write the rules

Use ASCII, one space after each key, LF line endings and one final LF. The file must fit in 16 KiB. Only version 1 is accepted. It identifies the format, not a revision. Keep the first eight lines in order. Repeat the six lines from `asset` through `second` once per asset. Sort assets by full ID in increasing ASCII order. Do not repeat IDs.

- `network` is the first two components of the asset ID. Use the IDs below. Do not use symbols.
- `action` must be `transfer`. Set `recipients` to `any` or a comma-separated list in strictly increasing ASCII order. Use only ASCII letters and digits for signer and recipient IDs. Case matters.
- `payment` caps the sum of all external transfers in one request. `fee` caps its maximum network fee in native units. Equality passes. Missing caps and arithmetic overflow fail.
- `daily` limits the last 24 hours. `second` sets the threshold for a second approval. Use `-` to disable that check. An enabled threshold requires an `approver` key.
- Use unsigned decimal integers through 2²⁵⁶ − 1 in asset base units. Do not use fractions, signs or leading zeros.

### Install trusted quotes

Set `currency`, `fiat-payment` and `fiat-fee` to `-` to skip quotes. Otherwise use three uppercase currency letters and two caps in minor units. Install a quote for the payment asset and one for the native fee asset, even for a zero fee. For Bitcoin, use the network ID for both. For EVM, Solana and HyperCore fees, append `:native` to the network ID. Install one quote if the IDs match.

Check the price and the offline clock yourself. Run `./sigmoid policy quote FILE` with this format and a final LF:

```text
version 1
asset btc:signet
currency USD
numerator 3
denominator 100
valid-from 1798761600
valid-until 1798847999
```

This example prices 100 satoshis at 3 US cents. Use positive 256-bit integers for the ratio. Both Unix times are inclusive whole seconds from 0 through 2⁴⁸ − 1. The signer multiplies each amount by its numerator and divides by its denominator. It rounds up to a whole minor unit. Both results must fit their respective caps. A product above 2²⁵⁶ − 1 fails even if the quotient would fit. Missing, malformed, mismatched or out-of-date quotes fail.

### Require a second approval

On a separate offline machine, the approver runs `./sigmoid policy approver` with a different mnemonic. Copy only the printed x-only public key into `approver` (64 lowercase hex digits). The dedicated path is `m/165'/0'`. Keep the mnemonic and passphrase off the payment signer and public wallet. Approval is required only when the payment total exceeds `second`. The signer rejects its own approval key. It cannot detect one person who controls two seeds.

Check the payment details. Obtain `CODE` from the trusted signer's review, never from the transaction creator. The approver runs `./sigmoid policy attest CODE EXPIRY > approval.attest`. Use Unix seconds without leading zeros (at most ten digits). At issue and verification, expiry must be between the current second and seven days ahead, inclusive. Copy the file unchanged to `approvals/CODE.attest` under the signer state directory. Create `approvals` if necessary. Use the 64 lowercase hex digits of the code in the file name.

The BIP340 signature covers SHA-256 of `sigmoid-attest-v1\nCODE\nEXPIRY` with LF separators and no final LF. It approves only that challenge. It can be reused until expiry.

### Count daily usage

The window includes reservations newer than 86,400 seconds ago through the current Unix second. There is no midnight reset. A native payment and its maximum fee share one limit. Token amounts use the token limit. A nonzero token fee also needs a native rule and uses its daily budget. A self-spend with only verified change counts only the fee.

The signer reserves the payment and fee together before signing. A failed signature, cancellation or abandoned payment never restores credit. Only time releases budget. An exact retry adds nothing, even after the original entry leaves the window. A different asset, amount or fee for the same code fails.

For Ethereum and HyperEVM, the signer counts each signed speed-up as a new payment. It reserves the full amount and maximum fee again. Only one transaction with that nonce can execute on the same chain, but the signer does not discount the other reservations.

A cancellation sends zero to the signing address with no call data. Only this form needs no recipient entry. It still needs a native rule on that network. Each new cancellation reserves its full maximum fee against the rolling daily limit. The fee cap and any fiat limits apply. The second approval threshold compares the payment amount, which is zero, not the fee. For `policy explain`, use the native asset and end the facts after the maximum `fee` line.

For Bitcoin, the signer records the spent `txid:vout` pairs in each new reservation. It recalculates usage from the entries in the window, oldest first. A replacement that spends all the same inputs and only raises the fee adds just the increase. Once the old entry expires, the replacement counts in full.

Two entries conflict if they spend a common input on the same network. If the new transaction includes every input of every earlier conflict in the window, subtract the largest conflicting payment plus fee from its payment plus fee. Count at least zero. Otherwise count the full debit. A child that spends a parent output (CPFP) shares no input with the parent. Both count in full. Older log entries without outpoints always count in full.

### Review and sign under a policy

Use the [signing commands](#signing) with the same network, input and options for both steps. No command or flag disables an enrolled policy.

- **Bitcoin:** Use `btc:mainnet`, `btc:signet` or `btc:regtest` for both network and asset. Use the hex master public key and satoshis. Copy addresses exactly from review: lowercase Bech32 or Bech32m, or case-sensitive Base58Check for P2PKH. Supply full previous transactions for all inputs, including Taproot. Only verified change is exempt. For multisig, include `--account FILE` at both steps. The code binds the descriptor.
- **Base:** Use `base:8453` or `base:84532` for the network. Append `:native` or `:erc20:CONTRACT` for the asset. Use the same address and amount formats as Ethereum. Ethereum rules do not authorize Base, even for the same signer.
- **Ethereum and HyperEVM:** Use the checksummed signer address and `evm:CHAIN` with decimal chain ID 1, 11155111, 999 or 998. Use `evm:CHAIN:native` or `evm:CHAIN:erc20:CONTRACT` with 40 lowercase contract digits without `0x`. List the native destination, token recipient or allowance spender as `0x` and 40 lowercase hex digits. Use wei or token base units. The maximum fee is the gas limit times the maximum fee per gas in wei. The signer refuses EVM transactions if this product exceeds 256 bits, even without a spending policy.
- **Solana:** Use `sol:mainnet` or `sol:devnet` and the fee payer's case-sensitive base58 public key. Supply an independently checked `--blockhash HASH` or `--nonce ACCOUNT --nonce-value VALUE`. For `sol:CLUSTER:native`, list base58 destinations. Repeated transfers all count. For `sol:CLUSTER:spl:MINT`, use the base58 mint and list the **wallet owner**, not the associated token account. Use lamports or token base units. The fee cap and native daily limit include 5,000 lamports for one signature, the priority fee and any account rent bound. Check ownership, mint precision, fees and rent independently.
- **HyperCore:** Use the checksummed EVM signer address. Use `hype:testnet:spot:7317beb7cceed72ef0b346074cc8e7ab` or `hype:mainnet:spot:0d01dc56dcaaca66ad901c959b4011ec`. List the destination as `0x` and 40 lowercase hex digits. One unit is 0.00000001 HYPE. Use `fee 0`. The signed action has no signer-controlled fee.

Review prints the rules digest and the decision on stderr. It does not reserve funds. If the request passes or only a second approval is missing, review prints the code on stdout. If the route cannot supply verified facts, review can print a diagnostic code. That code cannot authorize signing. Other denials return no code.

With facts, the code is SHA-256 of `sigmoid-review-v1\nSCOPE\nSIGNER\nRULES_DIGEST\nLENGTH\nFACTSTEXT`. `LENGTH` counts the canonical ASCII `FACTS` bytes, including their final LF. The route's trimmed input `TEXT` follows immediately. A diagnostic frame omits `LENGTH`, its LF and `FACTS`. A changed nonce or different internal JSON spacing can require a new reservation. Signing checks the code first. It checks the current rules, quotes, approvals and budget again before it releases a signature.

### Explain a decision and inspect usage

Save this example as `payment.facts`. Keep the six header lines in order. Use the same spacing, units and final LF as the rules. List every payment of this asset in output order. Omit only verified change. For a self-spend, end after `fee`.

```text
facts 1
network btc:signet
signer 03d902f35f560e0470c63313c7369168d9d7df2d49bf295fd9fb7cb109ccee0494
action transfer
asset btc:signet
fee 500
recipient tb1qexample
amount 4000
```

```sh
./sigmoid policy explain SIGNER < payment.facts
./sigmoid policy explain SIGNER CODE < payment.facts
./sigmoid policy usage SIGNER
```

`explain` reads up to 1 MiB. It runs the policy checks without secrets or a reservation. It shows the supplied facts, total, fee budget, rolling usage and decision on stderr. A pass prints `allowed` on stdout. A denial prints reasons on stderr and exits 1. Payment positions start at 1. Without a code it treats the request as new. With a code it checks for a duplicate and any required attestation. Facts do not include Bitcoin inputs, so `explain` cannot discount a new replacement. It cannot check self-approval, bind a supplied code to facts, verify a transaction or guarantee that signing will obtain the lock. `usage` shows the amount used and the daily limit of each enrolled asset.

### Protect and recover the state directory

Use the same `SIGMOID_HOME` (default `$HOME/.sigmoid`) for enrollment, review and signing. Rules live in `policy/SIGNER/NETWORK.rules`. Replace `:` with `-` in the network name, for example `evm-1.rules`. Only a missing signer directory with no old file means **no policy**. Review says so and uses the original code format. Missing, unreadable, invalid or mismatched rules in an enrolled directory block signing on that network.

First enrollment creates `usage/SIGNER.log`. Each LF-terminated line records Unix seconds, asset ID, payment amount, native fee and review code separated by spaces. The asset ID includes the network. Each network has separate payment and fee budgets in the shared log. A missing, unreadable or malformed ledger blocks signing. The signer refuses times earlier than the last entry.

Back up the entire directory, including approvals and `quotes/HASH.quote`. `HASH` is the lowercase SHA-256 hex digest of the ASCII asset ID without a newline. Protect the live directory and backups against changes. Deleting rules, redirecting the directory or restoring an old snapshot can bypass limits or erase reservations. A seed backup does not restore policy state.

An exclusive `usage/SIGNER.log.lock` covers the read, check and append. Contenders fail immediately. After a crash or write error, stop all signer processes. Check the log against exported signatures. Remove only the stale `.lock` file. Never reset the log to recover a lock.

## Signing

On a private offline terminal, run `./sigmoid create 12` or `./sigmoid create 24`.
Write down the words in order and retype them at the hidden prompt. Exit status zero
means they matched. No wallet file is created. Do not use a recorded terminal.
Each BIP39 passphrase selects a different wallet, including the empty passphrase.
If you use one, back it up separately. You need both to recover that wallet.

The signer clears its native entropy buffer, terminal input and confirmation buffers,
packed signing keys, secp256k1 blinding seed and expanded Ed25519 key on normal
and error returns. The mnemonic, normalized passphrase, BIP39 seed and derived
keys can remain in Bend values, runtime allocations and external libraries.
Clearing a buffer does not erase terminal history, swap or crash dumps. A forced
exit can prevent cleanup.

Review needs private derivation to identify the signer. It discards the signing
key before the approval callback. Bitcoin signing keeps the root until signing
finishes and derives each input key again after approval. This costs an extra
derivation per owned input but keeps child keys out of queued jobs.

Run `review` first. It prints the details to stderr and a SHA-256 code to stdout without signing. Check the signer, network, recipients, amounts and fees independently. Only then pass that code to `sign --network NETWORK --approve CODE` with the same input. The code covers the signing scope, public key or address and input text after trimming outer whitespace. A code is reusable and anyone can compute it. It detects changed requests, not permission from a person. Never accept a code from the transaction creator.

On success, `sign` writes only the signed transaction or exchange request to stdout. The offline signer never broadcasts it or fetches balances, nonces, blockhashes or fee estimates.

Each chain command requires `--network`. Choose `mainnet` explicitly for live transactions. Keep test and mainnet seeds separate. Solana messages and Bitcoin PSBTs do not carry a network ID.

| Command | Networks | Accepted signing requests |
| --- | --- | --- |
| `btc` | `mainnet`, `signet`, `regtest` | PSBT v0, BIP84, BIP86 or multisig with `--account` |
| `base` | `mainnet` (8453), `sepolia` (84532) | Offline EIP-1559 ETH transfers, `erc20:` transfers and `approve:` allowances |
| `eth` | `mainnet` (1), `sepolia` (11155111) | EIP-1559 native ETH, `erc20:` transfers, `approve:` allowances and mainnet-only `swap:` requests |
| `hype` | `mainnet` (HyperEVM 999), `testnet` (998) | HyperEVM native HYPE, `erc20:` transfers, `approve:` allowances or HyperCore HYPE `spotSend` |
| `sol` | `mainnet`, `devnet` | Native SOL (legacy or v0), `spl:` classic checked transfer, or one legacy `nonce:` SOL or `nonce:spl:` token payment |

### Sign a Governor vote offline

`sigmoid vote` accepts only OpenZeppelin Governor `Ballot` votes. Get the network and governor address independently. Check the proposal yourself: Sigmoid cannot tell what it does. Anyone with the signature can submit the vote. A signer with a spending policy cannot vote because a ballot has no payment facts.

For example, save this v4 ballot as `ballot.json`. The address is an example, not a verified governor.

```json
{
  "types": {
    "EIP712Domain": [
      {"name":"name","type":"string"},
      {"name":"version","type":"string"},
      {"name":"chainId","type":"uint256"},
      {"name":"verifyingContract","type":"address"}
    ],
    "Ballot": [
      {"name":"proposalId","type":"uint256"},
      {"name":"support","type":"uint8"}
    ]
  },
  "primaryType":"Ballot",
  "domain":{"name":"Example DAO","version":"1","chainId":11155111,"verifyingContract":"0x1111111111111111111111111111111111111111"},
  "message":{"proposalId":"42","support":1}
}
```

```sh
./sigmoid vote review --network eth:sepolia --governor 0x1111111111111111111111111111111111111111 < ballot.json
./sigmoid vote sign --network eth:sepolia --governor 0x1111111111111111111111111111111111111111 --approve CODE < ballot.json
```

After checking the review, replace `CODE` with its output. Signing prints a 65-byte `0x` signature, not a transaction. Use `eth` or `base` with `mainnet` or `sepolia`, or `hype` with `mainnet` or `testnet` for HyperEVM. Add `--path PATH` before `--approve` on both commands to use another account.

Support is 0 (against), 1 (for) or 2 (abstain). For v5, append `address voter` and `uint256 nonce` in that order to the ballot type and supply both values. The voter must be the signing account. The app name and version must each fit in 64 printable ASCII characters. Permits, orders, Safe requests, raw hashes and personal messages are refused.

### Compare an EIP-712 digest

Run `./sigmoid typed < message.json` to compare the `0x` digest with another tool or a hardware wallet. It needs no seed. It does not approve, review or sign the message. Matching digests do not mean the request is safe.

Supply one UTF-8 JSON object with `types`, `primaryType`, `domain` and `message`. Include `EIP712Domain` with at least one of `name`, `version`, `chainId`, `verifyingContract`, `salt` in that order. Use explicit integer widths, decimal strings without leading zeros, or JSON integers from −9007199254740991 to 9007199254740991. Hex integers, `-0`, fractions and exponents are refused. Prefix bytes and addresses with `0x`. Use complete byte pairs and lowercase or EIP-55 addresses.

The limit is 64 KiB, including whitespace. Sigmoid accepts up to 32 structs including the domain, 64 fields per struct, 64 characters per identifier, 256 items per array and eight nested structs or arrays including the root message. It rejects recursive or unused types, duplicate names, extra or missing fields and the aliases `uint`, `int` and `byte`.

### Base

Base uses Ethereum’s default path, `m/44'/60'/0'/0/0`. The same key gives the same address. Use `./sigmoid base address --network sepolia` or replace `sepolia` with `mainnet`. Review and sign an unsigned type 2 request with `base` instead of `eth` in the example below. Check the network and chain ID before approving.

**The fee limit covers execution only.** The signature and offline policy cannot limit L1 data or operator fees. Both may rise before inclusion. Do not sign if you need a hard total limit.

Use the EVM commands below with a local Base node to send ETH (including batches), transfer tokens or change allowances. Preparation, speed-up and cancellation print the unsigned payload first, then fee estimates. Sign only the payload. Allowance changes return the estimate in JSON. Review and preview show the estimate at the saved block. The desktop app shows Base profiles and separates the execution limit from the estimated data and operator fees.

Sync before preparing a speed-up or cancellation so its estimate matches the saved balance. Before sending, the wallet checks that the current balance covers the value, maximum execution cost and twice the sum of the current data and operator estimates. If a reply is lost, check `evm-status` before retrying the same signed bytes.

**Confirmed does not mean final.** The node saw the transaction succeed in a canonical block. A sequencer block can still be replaced. Check status again after a reorganization. The status and payment history show the total charged, including on failure, or “Fee unknown” if fee evidence is incomplete.

### Ethereum and HyperEVM

`eth`, `base` and `hype` use the same EIP-55 address at `m/44'/60'/0'/0/0`. For another key, use the same `--path "m/44'/60'/1'/0/7"` on `address`, `review` and `sign`, before `--approve`.

```sh
./sigmoid eth review --network sepolia < eth.hex
# After checking the review, replace CODE with its output.
./sigmoid eth sign --network sepolia --approve CODE < eth.hex > eth.signed.hex
```

Use `0x`-prefixed hex for an unsigned EIP-1559 type 2 transaction: `02` followed by the RLP list of chain ID, nonce, priority fee, max fee, gas limit, destination, value, empty data and empty access list. Sigmoid requires the chain ID for the selected network. For plain `0x` requests it rejects contract creation, nonempty calldata and access lists. [ERC-20 transfers and approvals](#ethereum-and-hyperevm-payments) use `erc20:0x` and `approve:0x` respectively. Ethereum mainnet swaps use `swap:0x`. Vault deposits and redemptions use `vault:0x`. Even empty calldata can invoke code at the destination.

### HyperCore

For a JSON `spotSend`, set `hyperliquidChain` to `Mainnet` or `Testnet` to match `--network`. On mainnet use `HYPE:0x0d01dc56dcaaca66ad901c959b4011ec`. The [Hyperliquid SDK](https://github.com/hyperliquid-dex/hyperliquid-python-sdk/blob/master/hyperliquid/utils/signing.py) uses `signatureChainId` `0x66eee` on both networks. Use a lowercase destination, a decimal string with up to eight fractional digits and a fresh timestamp in milliseconds. This testnet example has a fixed timestamp for reproducibility.

```sh
./sigmoid hype review --network testnet <<'JSON'
{"type":"spotSend","hyperliquidChain":"Testnet","signatureChainId":"0x66eee","destination":"0x1234567890abcdef1234567890abcdef12345678","token":"HYPE:0x7317beb7cceed72ef0b346074cc8e7ab","amount":"1.23456789","time":1797033000123}
JSON
```

Run `hype sign --network testnet --approve CODE` with the same input to produce the JSON exchange request with the action, nonce and EIP-712 signature. The signer does not place orders or submit the request. Use [the online wallet](#hypercore-spot-payments) to submit it.

### Solana

```sh
./sigmoid sol review --network devnet --blockhash "$HASH" < sol.base64
./sigmoid sol sign --network devnet --blockhash "$HASH" --approve CODE < sol.base64 > sol.signed.base64
```

Get a recent blockhash from a trusted node on the selected cluster and use it to build the transaction. Set `HASH` to that base58 value for review and signing. Sigmoid checks the message against it. It cannot verify the source or freshness of a blockhash offline. Do not copy it from an untrusted transaction.

The default Ed25519 path is `m/44'/501'/0'/0'`. Use the same `--path` for address derivation and signing. Supply a base64 legacy or v0 transaction with one empty 64-byte signature slot. The derived key must be the fee payer and sole signer. Plain base64 requests allow only native SOL transfers from that account through the System Program. [Classic SPL transfers](#solana-payments) require the `spl:` prefix. Neither format accepts lookup tables or unrelated instructions.

The signer requires one classic `TransferChecked` from the payer's associated account to the owner's associated account for that mint. The payer must authorize it.

With or without an enrolled policy, SOL and SPL messages may start with `SetComputeUnitLimit` and optionally `SetComputeUnitPrice`, in that order. The signer rounds `limit × price / 1,000,000` up to whole lamports. It rejects a price alone, duplicates and other compute instructions. Before `TransferChecked`, the payer may also create the recipient's associated account once (`Create` with empty data or `CreateIdempotent`). Both reserve 2,039,280 lamports for a classic 165-byte account, even if it already exists. Token-2022 is not supported. The SPL message keeps the six original keys in order and appends the System and Associated Token programs for creation, then the Compute Budget program if used. The offline review shows the priority fee, rent bound and total fee bound for these messages. Without a policy, check each amount yourself. The approval code binds the exact request.

#### Sign a durable Solana payment

For a delay of hours or days, use a durable nonce instead of a recent blockhash. [Register a nonce account and prepare the payment](#track-a-solana-nonce-account) on the command line. Check the cluster, nonce account, current base58 value and payer authority independently. Do not take the trusted value from the unsigned message.

```sh
./sigmoid sol review --network devnet --nonce "$ACCOUNT" --nonce-value "$VALUE" < durable.txt
./sigmoid sol sign --network devnet --nonce "$ACCOUNT" --nonce-value "$VALUE" --approve CODE < durable.txt > signed.base64
```

Prefix the unsigned base64 transaction with `nonce:` for SOL or `nonce:spl:` for classic SPL. Use a legacy message with one empty signature slot. Put the nonce value in the blockhash field. Start with `AdvanceNonceAccount`, then the optional compute instructions described above, then one payment. SPL may include one recipient account creation immediately before `TransferChecked`. No batches or lookup tables.

| Payment | Account keys in order, all distinct |
| --- | --- |
| SOL | Payer, nonce account, recipient, System Program, Recent Blockhashes sysvar |
| Classic SPL | Payer, nonce account, source, destination, mint, recipient owner, Token Program, System Program, Recent Blockhashes sysvar |

Append the Associated Token Program for creation, then the Compute Budget Program if used. Only the payer signs. The payer, nonce account and transfer accounts (SOL recipient or SPL source and destination) are writable.

Check the account, value, payer, recipient, amount, budget and fee bound. The usual spending rules apply at signing. **The signature does not expire while the nonce value remains unused.** Anyone holding the signed transaction can submit it later. A failed transaction can consume the nonce and charge the fee. Check the signature status and nonce account before signing a replacement.

## Bitcoin

`xpub` prints three lines: the account public key, the checksummed receive descriptor and the checksummed change descriptor. Use `m/84'/0'/0'` on mainnet (`xpub`) or `m/84'/1'/0'` on signet and regtest (`tpub`). Replace `84'` with `86'` for Taproot. Address paths end in `/0/index` for receive or `/1/index` for change.

Transfer only the public output. Set `RECEIVE` and `CHANGE` to lines two and three. Import them into a new named profile with a trusted local node:

```sh
./sigmoid-wallet --db public.db import-btc savings --network regtest --port 18443 --cookie "$HOME/.bitcoin/regtest/.cookie" "$RECEIVE" "$CHANGE"
```

Compare the first address with the offline signer. The pair identifies the same account and origin, but the checksum does not authenticate the source. Signet and regtest share the same extended key format.

For a hardware wallet, export the account's receive and change descriptors from the device. Do not type the device seed into Sigmoid. Read the first receive address on the device screen and pass it as the last argument: `import-hardware NAME --network NETWORK --port PORT --cookie FILE "$RECEIVE" "$CHANGE" ADDRESS`. The wallet derives the same address from the descriptors and saves the profile only when both match. It accepts public BIP84 and BIP86 account keys with a key origin and refuses private keys. The check does not cover later addresses, so confirm each receive address on the device before use.

For multisig custody, import a native SegWit sorted multisig account with `import-multisig NAME --network NETWORK --port PORT --cookie FILE "$RECEIVE" "$CHANGE"`. Each descriptor has the form `wsh(sortedmulti(K,[FINGERPRINT/48'/COIN'/ACCOUNT'/2']XPUB/0/*,...))#CHECKSUM`, and the change descriptor differs only in `/1/*`. The wallet accepts 2 to 15 distinct public cosigner keys at BIP48 P2WSH origins on the selected network and a threshold from 1 to the key count. It builds the script for the first three addresses of each branch and requires Core to derive the same addresses. Key order does not change the addresses. The import saves the profile and descriptors. `receive`, `change`, `discover`, `sync`, `restore`, `balance`, `utxos` and `history` work for a multisig profile as for a single-key one. Profiles with the same keys and threshold share address cursors in any key order. A different key set or threshold has its own cursors. For `restore`, pass the fingerprint of the first cosigner in the descriptor. `prepare` and `build` fund a multisig payment as for a single-key profile. The PSBT carries the witness script and the key origin of every cosigner for each input and for the change output. The fee covers an empty stack item, one signature of at most 73 bytes for each required signer, and the script. `bump` and `cpfp` work for a submitted multisig plan as for a single-key one. `bump` prices the relay increment with the multisig weight bound and keeps the witness script and cosigner origins. `cpfp` reserves the next multisig change address. The cosigners sign the new PSBT, and `combine` collects the signatures.

For a hardware cosigner, `export-device PLAN` also accepts a multisig plan. The wallet derives every cosigner key from the stored descriptor at the branch and index that each input claims. It exports the plan only when each input has its full previous transaction, spends the script of those keys, and carries that witness script and exactly those key origins. An output with a key origin must be change of the account on branch 1 with the same evidence. The summary shows the threshold, the cosigner fingerprints, each output and the fee. Compare them on the device. Pass the PSBT that the device returns to `combine` with the other partial PSBTs.

Each software cosigner keeps the checksummed receive descriptor of the account in a file and enrolls it once: `./sigmoid btc enroll --network regtest --account account.txt`. The command checks the descriptor, checks that this signer holds one of its keys, and prints the account fingerprint, which is the first receive address of the account. The fingerprint is the same for any key order and changes with the threshold or any key. Compare it with the other cosigners and with the first address of the public wallet. The cosigner then signs offline: `./sigmoid btc review --network regtest --account account.txt < unsigned.psbt`, then `./sigmoid btc sign --network regtest --account account.txt --approve CODE < unsigned.psbt > partial.psbt`. The signer cannot learn the cosigner set from a PSBT, so the file must come from a source that you trust. Each review shows the fingerprint again. The review also shows the threshold, the cosigner fingerprints, every output, the outputs that are change of the account and the fee. The signer requires the full previous transaction of every input. It signs an input only when the cosigner keys of the descriptor give its witness script and the spent output pays that script, and it refuses an output that claims the account but pays another script. The approval code covers the descriptor and the PSBT bytes, so it does not transfer to another signer set or a changed transaction. The signer adds only its own signature and keeps the signatures of other cosigners. A cosigner can sign the unsigned PSBT or a partial one.

Collect the partial PSBTs with `cat a.psbt b.psbt | ./sigmoid-wallet --db public.db combine order1 > signed.psbt`, one PSBT for each line. The command needs no node. It takes signatures only from PSBTs with the saved unsigned transaction. It refuses a signature under a key that the saved plan does not list for the input, a second and different signature of one key, and any sighash type other than ALL. It prints the saved plan with the signatures only when each multisig input has signatures of at least the threshold number of different cosigners. Then run `preflight` and `broadcast` as for a single-key plan. It verifies each signature with libsecp256k1 against the saved plan and refuses one that does not verify. `preflight` applies the same checks, and Core verifies each signature and the script again. The order of the partial PSBTs does not change the final transaction.

Use `receive` to reserve the next address. Until `discover`, `sync` or `restore` completes discovery for this profile, the wallet knows only the local cursor. It can issue a used address. `receive` warns on stderr and prints only the address on stdout. This lets you reserve addresses when discovery is unavailable. Run `discover` first to reduce the risk of reuse.

`change` reserves an internal address instead. Both commands require a descriptor pair. Each successful call advances its branch before printing the address. The address in `list` identifies the profile. Do not use it as a fresh payment address. Profiles with the same account key share cursors within one database. Do not issue addresses from independent database copies.

```sh
./sigmoid-wallet --db public.db receive savings --network regtest --port 18443 --cookie "$HOME/.bitcoin/regtest/.cookie"
```

```sh
./sigmoid-wallet --db public.db discover savings --network regtest --port 18443 --cookie "$HOME/.bitcoin/regtest/.cookie" sigmoid-scan 0 20
```

The last three arguments are a dedicated, loaded, watch-only Core descriptor wallet, a birthday in Unix seconds and a gap limit (1–1000). Use `0` for full history. Discovery imports both public branches and checks historical receipts, including spent coins. It stops after at least the requested gap beyond activity and existing reservations. A later payment beyond that gap may go undetected. Use a larger gap if needed.

Each descriptor rescan can take up to two hours. Run the same command after interruption to resume at the last committed window. A changed chain tip or scan configuration starts a new scan. Discovery refuses a node that is still syncing. Results are used indices, not balances.

A pruned node works if Core can scan from the birthday or Sigmoid already recorded a successful scan that covers the requested range and birthday. Keep both the public database and the Core wallet. On all nodes, Sigmoid saves a matching `sigmoid-scan:` label for each descriptor in the Core address book. Do not copy or edit these labels. **Never pay these addresses.** No one has the scripts to spend their outputs.

A fresh wallet, an earlier birthday or a larger range can require blocks that Core has pruned. Use an unpruned node, or a later birthday only if it still predates all activity. Core includes a two-hour margin before the birthday.

Replace `discover` with `sync` to update the local ledger. This requires SQLite 3.38 or newer with JSON support. Each report shows the saved block hash. Run `sync` again for current data.

```sh
./sigmoid-wallet --db public.db balance savings && \
  ./sigmoid-wallet --db public.db utxos savings && \
  ./sigmoid-wallet --db public.db history savings
```

`balance` counts only confirmed, mature, unspent outputs. `utxos` also shows pending and immature outputs. `history` includes spent outputs and the spending transaction IDs. Discovery advances each branch past observed addresses without rolling back local reservations.

After a chain reorganization, run `sync` again. It finds the last common block, removes disconnected transactions and replays the active history. It checks pending spends against the local mempool. An interrupted replay leaves the previous snapshot available. Address reservations never roll back.

Check a payment without opening a database or contacting Core:

```sh
./sigmoid-wallet payment mainnet 2 1000 1 1 "$ADDRESS" 0.001
```

Arguments are the network, whole sat/vB, maximum fee in satoshis, P2WPKH input count, key-path P2TR input count and one or more `ADDRESS BTC` pairs. Use at most eight decimal places. The default dust floors are 294 sat for P2WPKH and 330 sat for P2TR. The weight bound includes only the listed outputs. Include a change output if needed. This checks a budget, not available funds or live node policy.

`select NETWORK SAT_PER_VB MAX_FEE_SAT CHANGE_PURPOSE ADDRESS BTC COIN...` tries supplied coins in order. Each coin is `TXID:VOUT:SAT:PURPOSE:STATE`. Use a lowercase txid, purpose `84` or `86` and state `free`, `pending` or `locked`. Only free coins qualify. The first eligible prefix that covers the payment and fee wins. Excess below the change threshold goes to the fee only if the cap permits it. This calculation does not verify or reserve outpoints.

```sh
./sigmoid-wallet --db public.db prepare savings --network regtest --port 18443 --cookie "$HOME/.bitcoin/regtest/.cookie" order1 --rate 2 1000 "$ADDRESS" 0.001 > unsigned.psbt
```

Run `sync` first. Use a unique plan name, then `--rate` in sat/vB or `--blocks` with a confirmation target, a fee cap in satoshis and one or more `ADDRESS BTC` pairs. Preparation checks the saved tip and live outpoints. It reserves inputs and change before exporting the unsigned PSBT. It does not sign or broadcast. Use `--db public.db export-psbt order1` to recover the file or `--db public.db abandon order1` to release inputs. Abandonment cannot invalidate copies you already exported.

Use `freeze NAME TXID:VOUT` or `unfreeze NAME TXID:VOUT` with `--db FILE`. Frozen coins stay visible in `utxos` but do not count toward spendable balance. To limit `prepare`, put `--only TXID:VOUT,TXID:VOUT` after the fee cap. Every listed coin must be available. The wallet can use a subset.

For a batch, replace the address and amount pairs with `--batch payments.csv`. Use UTF-8 with LF or CRLF and the exact header `address,amount,reference`. Each of up to 128 payments gets its own line. The file must fit in 24 KiB. Do not quote fields or add blank lines. Use BTC with up to eight decimal places, without signs, spaces, exponents or extra leading zeros. Use a trailing comma for an empty reference. Otherwise use up to 64 printable ASCII characters without commas or double quotes.

```sh
printf 'address,amount,reference\n%s,0.001,invoice A\n%s,0.001,invoice B\n' "$ADDRESS" "$ADDRESS" > payments.csv
./sigmoid-wallet --db public.db prepare savings --network regtest --port 18443 --cookie "$HOME/.bitcoin/regtest/.cookie" payroll --rate 2 1000 --batch payments.csv > unsigned.psbt
./sigmoid-view --db public.db reconcile payroll
```

Equal amounts to the same address require distinct nonempty references. They are separate payments, in file order. Different amounts need no reference. One bad row rejects the file without reserving coins. References stay in the wallet database, not in the PSBT. Check every address and amount offline.

Run `sync` before checking settlement. Both `sigmoid-wallet` and `sigmoid-view` accept `--db public.db reconcile payroll`. They return the same JSON or refuse a mismatch with the saved outputs, including change. Each row gives its file line (`row`, starting at 2), `reference`, `address`, `sats` and zero-based `output_index`.

For a signing device, run `--db public.db export-device order1 > order1.psbt`. The command prints the saved PSBT v0 only when each input carries its full previous transaction, a matching witness UTXO and one key origin under the imported account, and each output with a key origin is change of that account. It prints the plan, each output with its amount, the change mark and the fee to stderr. Compare those lines with the device screen. The command uses no network and the file holds no secret.

Move `unsigned.psbt` to the offline machine. Check the review before replacing `CODE` with the approval code.

```sh
./sigmoid btc review --network regtest < unsigned.psbt
./sigmoid btc sign --network regtest --approve CODE < unsigned.psbt > signed.psbt
```

When a device returns a PSBT, run `--db public.db import-signed order1 < returned.psbt > signed.psbt`. The command needs no node. It refuses a return whose transaction differs from the saved plan, an input with no signature, an ECDSA signature under a key that the saved plan does not list for that input, and any sighash type other than ALL or the Taproot default. It then verifies each signature with libsecp256k1 against the message that the saved plan fixes: BIP143 for native SegWit and BIP341 for a Taproot key path. A Taproot signature is checked against the output key of the spent script, so a signature for another key is refused. `preflight` applies the same checks, and Core verifies the signatures and the scripts again.

After offline signing, check the signed PSBT against the saved plan. This prints the finalized transaction hex only if Core accepts it for the mempool. It does not broadcast.

```sh
./sigmoid-wallet --db public.db preflight order1 --network regtest --port 18443 --cookie "$HOME/.bitcoin/regtest/.cookie" < signed.psbt > checked.hex
```

Only `broadcast` submits a payment. Pass the exact preflight hex on stdin. If the reply is lost, retry with the same plan and file. The wallet checks the saved transaction ID with the watch-only Core wallet first. A transaction ID is not proof of confirmation.

```sh
./sigmoid-wallet --db public.db broadcast order1 --network regtest --port 18443 --cookie "$HOME/.bitcoin/regtest/.cookie" < checked.hex
```

Run `sync` again, then `--db public.db status savings TXID`. The snapshot shows confirmation depth, pending or detached payments, and competing spends. A mempool rival is a replacement. A mined rival is a conflict. The spendable balance excludes reserved inputs. A confirmed spend releases its reservation. A reorg restores it if the spend leaves the chain.

To replace a pending payment, use the original plan ID, a new plan ID, the new **total fee** and its absolute cap, both in satoshis:

```sh
./sigmoid-wallet --db public.db bump order1 --network regtest --port 18443 --cookie "$HOME/.bitcoin/regtest/.cookie" order2 800 1000 > replacement.psbt
```

This reduces only wallet change. It refuses to add inputs or leave dust. Review and approve the replacement offline, then preflight and broadcast the new plan. Abandoning an unsigned replacement leaves the original payment active.

To accelerate a submitted payment without replacing it, sync first. Use `cpfp PARENT` with the same network, port and cookie flags, then `CHILD VOUT CHILD_FEE_SAT PACKAGE_CAP_SAT`. Choose the pending change output. The wallet prints the parent, child and combined fees to stderr. Review and sign the child PSBT separately, then preflight and broadcast it by its own plan ID.

### Bitcoin signing requirements

For supplied public funding records instead of the saved ledger:

```sh
./sigmoid-wallet build public.db savings regtest 2 1000 "$ADDRESS" 0.001 --inputs "$FUNDING" > regtest.psbt
```

`build` takes the database, change profile, network, sat/vB, fee cap in satoshis, recipient pairs and public funding records. Each record is `TXID:VOUT:PREVIOUS_TX_HEX:FINGERPRINT:ACCOUNT_PATH:XPUB:BRANCH:INDEX`. The builder checks the full funding transactions and derives each input script from the supplied public account. It reserves internal change only when needed. It does not check whether the coins are still unspent or lock them. Verify the change profile before use. Never supply private keys.

The unsigned and signed files contain base64 PSBT v0 text. Sigmoid prints every output and the fee to stderr. Check change addresses as well as recipients. On mainnet each input must include the full previous transaction. Sigmoid checks its transaction ID and output against the outpoint. On test networks, a witness-only UTXO can make the fee depend on amounts supplied by the PSBT creator. Verify them independently.

Sigmoid signs matching BIP84 P2WPKH and BIP86 Taproot key-path inputs. It requires UTXO data for every input, checks derived public keys and scripts, and accepts only SIGHASH_ALL or the Taproot default. Unsupported output scripts stop signing. For reproducible tests, Schnorr signing uses zero auxiliary data.

BIP143 does not commit to the amounts of other inputs. When Sigmoid signs a P2WPKH input, it requires the full previous transaction for each input it skips. Taproot default and ALL commit to all supplied input amounts and scripts. Neither signature type proves that a previous output exists on the network.

Use each address exactly as review prints it: lowercase Bech32 or Bech32m, or case-sensitive Base58Check for P2PKH. The signer checks every recipient and adds the payments before signing, including when another cosigner has already signed. The policy uses the same output scripts and amounts as review. Only verified change is excluded. For BIP84 and BIP86, the signer derives the key on branch 1 and checks both the key and the output script. A missing or false origin does not exempt a payment. For multisig, a claimed local output must match the account's branch 1 script or signing stops. Review still shows every output.

### Bitcoin recovery

Repeat `btc xpub` offline with the original mnemonic, passphrase, network and account path. Import the two descriptors with `import-btc` in a new database. Before issuing addresses, run the following command with a fresh Core watch-only wallet:

```sh
./sigmoid-wallet --db public.db restore savings --network regtest --port 18443 --cookie "$HOME/.bitcoin/regtest/.cookie" restore-wallet 0 20 "$KNOWN_FINGERPRINT" 100 40
```

The last two numbers are the next unissued receive and change indices. Use saved high-water marks if available. The scan covers both ranges and continues until the gap after activity. A birthday that is too late or a gap that is too small can hide funds. Compare the fingerprint with an independent backup. It detects mistakes but does not authenticate the whole descriptor. Retry interrupted recovery with `restore`. The chain cannot recover local labels, plans or addresses issued but never used.

## Ethereum and HyperEVM payments

For offline ERC-20 review and signing, prefix the unsigned type 2 hex with `erc20:`. Plain `0x` requests still require empty calldata. This format accepts only `transfer(address,uint256)` with zero native value and an empty access list. Check the chain ID, contract, recipient and integer base units. The signer cannot verify what the contract does.

For an offline allowance, use `approve:0x02` followed by the hex RLP list with the token contract as destination, zero native value and an empty access list. Data must be exactly `095ea7b3`, 12 zero bytes, a nonzero 20-byte spender and a 32-byte unsigned big-endian amount. Use the same `eth` or `hype` review and sign commands. Zero revokes access. The signer refuses 2²⁵⁶ − 1. A grant lets the spender move tokens later. Before changing a nonzero allowance, revoke it, wait for confirmation and check the remaining allowance and balance. The spender may use the old allowance before the change confirms.

For an ERC-4626 vault on `eth`, `base` or `hype`, give the signer a line starting with `vault:0x02` followed by the unsigned type 2 transaction’s hex RLP list. Supply both addresses independently. For example:

```sh
./sigmoid eth review --network mainnet --vault "$VAULT" --asset "$ASSET" < request.txt
./sigmoid eth sign --network mainnet --vault "$VAULT" --asset "$ASSET" --approve CODE < request.txt
```

Check the vault and its underlying token yourself. The signer cannot verify their relationship. It accepts only `deposit(assets, receiver)` or `redeem(shares, receiver, owner)` with your account as receiver and owner. Check the exact input in base units. **There is no minimum output.** A preview is not part of what you sign. The vault can change its rate, fees or code and pay less than you saw.

Approve only the exact deposit amount for the vault separately. Redeeming your own shares needs no allowance. An enrolled policy must allow the vault as recipient. Deposits and allowances each count against the underlying token budget. Redemptions count against the share token budget, using the vault address.

For an offline swap, give `sigmoid eth review --network mainnet` a line starting with `swap:0x02` followed by the unsigned type 2 transaction’s hex RLP list. Use the same line with `sigmoid eth sign --network mainnet --approve CODE`. Use `evm-swap-prepare` to build the request from a saved quote.

Only the [original Uniswap v3 SwapRouter](https://developers.uniswap.org/docs/protocols/v3/deployments/v3-ethereum-deployments) at `0xe592427a0aece92de3edee1f18e0157c05861564` is accepted. Use zero ETH and an empty access list. The data must be `414bf389` followed by eight standard ABI words: two different nonzero token addresses in trade order, the pool fee (100, 500, 3000 or 10000 per million), your signing address, the deadline in Unix seconds (0 through 4294967295), the exact input, the minimum output and a zero price limit. Both amounts must be positive.

Check both contracts and the amounts in base units. The signer cannot identify tokens, check the price or tell if the deadline has passed. Compare the UTC time against a trusted clock. An expired swap can still cost gas. Approve only the exact input for the router separately. An enrolled policy must allow the router as a recipient of the input token. The allowance and the swap each count against the token budget, with a separate maximum fee for each transaction.

Use a loopback JSON-RPC endpoint. Set `PIN` to a trusted block hash from a source independent of that endpoint. The first sync pins it to the profile. Use the same hash on each sync.

- Ethereum (`eth`): use the genesis hash.
- Base (`base`): use `0xf712aa9241cc24369b143cf6dce85f0902a9731e70d66818a3a5845b296c73dd` for mainnet or `0x0dcc9e089e30b90ddfc55be9a37dd15bc551aeee999d2e2b51414c54eaf934e4` for Sepolia.
- HyperEVM (`hype`): choose a recent block on the correct network from an independent block explorer. The official nodes do not serve block zero. The wallet checks the chain ID, looks up the anchor by hash and checks the hash at its height. If the node drops the anchor, use a node that still serves it or create a new profile with a recent trusted anchor.

```sh
./sigmoid-wallet --db public.db evm-sync alice 8545 "$PIN" 100
./sigmoid-wallet --db public.db evm-show alice
```

The last argument selects the most recent 1–10000 blocks. Each sync replaces that window. History includes successful top-level native transfers, not contract-internal movements. It is incomplete unless the window reaches block zero with the pinned hash. The base fee is in wei at the displayed block.

Ethereum and Base read balances, code, gas estimates and simulations at the specified block hash. Preparation requires that block to remain the latest. The pending nonce is a separate mempool observation.

The [official HyperEVM RPC](https://hyperliquid.gitbook.io/hyperliquid-docs/for-developers/hyperevm/json-rpc) supports only `latest` for state reads, gas estimates and simulations. Native and token balances are read **at or after** the displayed block. Reads can span several blocks. The saved block must still be canonical at its height. The wallet checks the latest nonce, which can miss pending payments. In the v1 reader, `genesis` holds the anchor, the observation `hash` marks this lower bound and `pending_nonce` holds the latest nonce.

Prepare a native payment after sync. The four numbers are canonical RPC hex quantities in wei: value, priority fee per gas, maximum fee per gas and maximum total gas cost. The wallet checks the recipient code and reserves the nonce before it prints the unsigned transaction.

Native payments, token transfers, approvals, swaps, vault calls and HyperCore deposits share a nonce for the same sender and chain ID. A different profile or trusted block does not release it. Another network can use the same number. If an older wallet saved conflicting plans, Sigmoid names them and refuses a new payment at that nonce. You can still check or submit the saved payments. Separate wallet databases do not share reservations.

For native and ERC-20 payments, the wallet asks the node to estimate gas. It uses the higher of the estimate and the minimum: 21,000 for native payments or 100,000 for ERC-20. A new account can cost more. The wallet refuses a limit above 16,777,216 or a maximum fee above your budget. It simulates the payment with the selected limit. Check the gas limit and execution fee bound in wei on the offline signer.

```sh
./sigmoid-wallet --db public.db evm-prepare alice 8545 rent "$TO" 0xde0b6b3a7640000 0x77359400 0x6fc23ac00 0x23cfb4e356000
```

For several native payments, use the Bitcoin batch CSV format above (`address,amount,reference`, up to 128 rows and 24 KiB). Enter positive amounts in ETH or HYPE with up to 18 decimal places. Repeated addresses and amounts need distinct nonempty references. References stay local. Use a batch name of up to 60 letters, digits, hyphens or underscores.

```sh
./sigmoid-wallet --db public.db evm-prepare alice 8545 payroll --batch payments.csv 0x77359400 0x6fc23ac00 0x10000000000000
./sigmoid-view --db public.db reconcile payroll
./sigmoid-view --db public.db plan payroll-1
```

The last number caps the sum of maximum execution fees in wei. On Base, each row also needs twice the estimated data and operator fees in available ETH. The wallet refuses a hard total fee cap (`--total-fee-cap`). The wallet saves all plans and reserves consecutive nonces together, or saves nothing. Each plan has its own fee limit. **This is not atomic on chain.** Earlier payments can land while later ones do not. A missing nonce blocks later payments. Review, approve and submit `payroll-1`, `payroll-2` and so on separately, in order. Ethereum and Base require the next pending nonce. On HyperEVM, wait for the previous transaction to be mined.

To resume, run `evm-status PLAN PORT` for each attempted payment, then `reconcile payroll`. Retry the same signed transaction if missing, or use `evm-speed-up` or `evm-cancel` on its original plan. Do not prepare a new batch to retry. `reconcile` reads saved states, not the node. It reports requested, confirmed, pending (including unsent or uncertain) and failed (including cancelled) amounts in wei. `fee` and `cap` describe the original batch. Base reports `executionMaxWei` and `executionBudgetWei` instead. Replacements need their own fee approval and can cost more.

For a `hype` profile, use `hyper-deposit NAME PORT PLAN VALUE PRIORITY MAX_FEE_PER_GAS GAS_BUDGET` to [move HYPE to HyperCore](https://hyperliquid.gitbook.io/hyperliquid-docs/for-developers/hyperevm/hypercore-less-than-greater-than-hyperevm-transfers). Use the same hex quantities. The wallet sets the destination to `0x2222222222222222222222222222222222222222` and requires contract code there. `evm-prepare` refuses this address on HyperEVM. Other native recipients must have no code.

The deposit credits the signing address's own HyperCore spot balance. HyperCore uses eight decimal places, so the wallet and signer require a positive multiple of 10,000,000,000 wei. HyperCore would burn the remainder. If you use a recipient allowlist, add `recipients 0x2222222222222222222222222222222222222222` to the native HyperEVM rule. The usual HYPE payment and fee limits apply. An ERC-20 transfer to that address is not a HYPE deposit.

To preview a saved payment, replacement or cancellation without signing or submitting it, run:

```sh
./sigmoid-wallet --db public.db evm-preview rent 8545
```

The JSON report shows simulated balance changes in base units at one block. It excludes network fees from each change. `fee.max` is the maximum fee in wei. Base instead shows the execution maximum and estimates for data, operator and total fees. Token decimals are `null` if you did not track them. A `partial` report lists missing balances. `failed` means the simulated payment failed. `unavailable` means the node could not provide a consistent simulation. Check `status` even when the command exits successfully.

The node must support `eth_simulateV1` with state overrides. The wallet reads balances, not transfer logs. A contract can lie about its balances or behave differently at the simulated gas price of zero. The report does not predict settlement or show a HyperCore spot credit.

Take the unsigned payment from preparation, not the preview report, to the offline signer for review. Preparation does not submit it. After approval, submit the signed hex explicitly. Query the outcome without resubmitting:

```sh
./sigmoid-wallet --db public.db evm-submit rent 8545 < signed.hex && \
  ./sigmoid-wallet --db public.db evm-status rent 8545
```

The wallet recovers the sender locally and checks the signed fields against the saved plan. If the reply is lost, check status first. Repeat submission with the same bytes only if the transaction is missing and the nonce is free.

Use any plan name to check the entire nonce family. Both commands check all saved hashes. They list pending hashes or name the plan and hash that confirmed or failed on chain. A failed transaction still consumes the nonce. An unsigned plan stays `prepared`, but you cannot send it once another transaction consumes its nonce.

If the nonce was consumed without a known receipt, the winner is unknown. A node can lack receipts. Contradictory replies leave saved states unchanged. Do not retry on either result. Check status again. A reorganization can remove a winner. The wallet checks the receipts again even if it saved a confirmation.

HyperEVM exposes only the latest nonce. The wallet can report a pending transaction by hash. A missing hash does not rule out a pending payment. The wallet cannot see the full pending pool or detect a change that the node does not report.

To speed up an unconfirmed native payment, ERC-20 transfer, allowance change, swap, vault call or HyperCore deposit, use `evm-speed-up ORIGINAL PORT NEW_PLAN PRIORITY MAX_FEE_PER_GAS GAS_BUDGET`. Always name the original plan first. The wallet keeps its signed transaction and saves a new plan. Only the two fee rates change. Use hex quantities in wei per gas and a total budget in wei.

```sh
./sigmoid-wallet --db public.db evm-speed-up rent 8545 rent-fast 0xb2d05e00 0x9502f9000 0x35b60b7980000
```

Raise each rate by at least 10% over **every** earlier plan for this nonce. Round up to a whole wei. A zero priority fee must rise to at least one wei. [Geth](https://github.com/ethereum/go-ethereum/blob/9c1288ed3d5ef8ae622091d23e121b2de9d70295/core/txpool/legacypool/list.go#L410-L426) requires both rates to increase and rounds its [default 10% threshold](https://github.com/ethereum/go-ethereum/blob/9c1288ed3d5ef8ae622091d23e121b2de9d70295/core/txpool/legacypool/legacypool.go#L163) down. Nodes can require more and still refuse the replacement.

Review and approve the new request offline. The old approval cannot sign it. Use `evm-submit rent-fast 8545` with the new signed bytes. Check either plan with `evm-status`. A speed-up does not guarantee that the original will lose.

To try to cancel an unconfirmed native payment, token transfer, allowance change, swap, vault call or HyperCore deposit, use `evm-cancel` with the same arguments and fee rules. Name the original even if you prepared a speed-up. This example raises both rates above the example speed-up:

```sh
./sigmoid-wallet --db public.db evm-cancel rent 8545 rent-stop 0xee6b2800 0xba43b7400 0x47868c0000000
```

**The original payment can still confirm first.** The new plan sends zero to your own address with the same nonce and no call data. The wallet checks that the address has no code and estimates gas again. If the cancellation confirms first, you pay its fee. Check the address, network, nonce and fee offline. Approve this request separately. Submit its signed bytes with `evm-submit rent-stop 8545`. Check `evm-status` for each plan. A confirmed cancellation does not mean the original payment succeeded.

For a deposit, use the same `evm-submit` and `evm-status` commands. After confirmation, use `hyper-sync NAME PORT 0` with the HyperCore proxy to check the spot credit.

Activate a new HyperCore account before you deposit. The first transfer to it from another HyperCore account activates it and costs [one USDC or other quote token](https://hyperliquid.gitbook.io/hyperliquid-docs/for-developers/api/activation-gas-fee). HyperCore holds a deposit to an account that is not active in escrow. The amount cannot be spent. `hyper-sync` and `hyper-show` report it apart from the available balance. After an upgrade from v0.2.0 or earlier, run `hyper-sync` once before `hyper-show`.

After `evm-sync`, use `evm-token NAME PORT ID CONTRACT DECIMALS` to add or refresh an ERC-20 balance. The local ID pins the network, trusted block, contract and decimals. Use `-` for base units without a decimals call. `evm-token-show NAME ID` prints the last snapshot. Token names and symbols are not used. Sigmoid accepts balances, decimals and allowances only as [one 32-byte word](wallet/abi-proof.bend).

After `evm-sync`, use `evm-vault NAME PORT VAULT ASSET [AMOUNT]` with the ERC-4626 vault and underlying token addresses. See your shares and how many assets the vault says you would get for them now. Add an amount in decimal asset base units to preview a deposit. The wallet shows both balances, limits and estimated fees. It saves nothing and makes no approval or payment.

The node must support reads at one block hash, including on HyperEVM at or after the synced block. **A preview is not a guarantee.** The vault can change its rate, fees or code.

To deposit, use `evm-approve` for the vault and the exact amount. Confirm the approval and sync again. To redeem your own shares, skip the approval.

1. Run `evm-vault-prepare NAME PORT PLAN VAULT ASSET deposit|redeem AMOUNT PRIORITY MAX_FEE_PER_GAS GAS_BUDGET`. Give the asset amount for `deposit` or the share amount for `redeem` in decimal base units. Give the fees in hex wei.
2. Check the two addresses independently. Review and sign the `vault:0x02…` line offline with `--vault VAULT --asset ASSET`. Send the signed bytes to `evm-submit PLAN PORT` on standard input. The wallet shows both previews and refuses to send if the fresh one is lower. **This local check does not bind the vault after sending.** A refusal leaves the nonce reserved. To prepare again at a new rate, confirm a cancellation and sync first.
3. Check `evm-status PLAN PORT`, especially after a lost reply. Compare the observed assets and shares with the preparation estimate. Confirmation alone does not prove delivery. A revert still costs gas.

On Ethereum mainnet, `evm-swap-quote NAME PORT ID TOKEN_IN TOKEN_OUT FEE AMOUNT_IN BPS SECONDS` saves a quote from one Uniswap v3 pool. Use a new quote ID and the two contract addresses in the order you want to trade. Give the pool fee in parts per million (100, 500, 3000 or 10000), the exact input in decimal base units, a slippage limit of 0 to 500 whole basis points and a deadline of 1 to 86400 seconds from the block time.

The wallet rounds the minimum output up to the next whole base unit when needed. It shows the deadline in UTC. The swap would fail after that time, even if you spent the time reviewing it offline. The node supplies the price. Check it against another market yourself. This command does not reserve funds, approve tokens or create a transaction.

1. Use `evm-approve` below to grant the router `0xe592427a0aece92de3edee1f18e0157c05861564` exactly the input amount. Sign and submit the approval separately. Wait for confirmation, check the allowance and run `evm-sync` again.
2. Run `evm-swap-prepare NAME PORT PLAN QUOTE PRIORITY MAX_FEE_PER_GAS GAS_BUDGET`. Use the saved quote ID and hex fee quantities in wei. A quote can fund one plan. If its block is more than five minutes old or no longer canonical, request a new quote. The wallet never changes the price or approves tokens for you.
3. Review and sign the printed `swap:0x02…` request offline. Send the signed bytes to `evm-submit PLAN PORT` on standard input. The wallet checks balances, allowance and the simulated output before preparation and submission. **Simulation can become stale before inclusion.** The signed call enforces the minimum and deadline. A revert still costs gas.
4. Check `evm-status PLAN PORT`, especially after a lost reply. Retry only the same bytes. A confirmation is not final. Check the separate swap result for the input spent and output received. Missing or conflicting evidence means the wallet cannot verify delivery. A speed-up keeps the same swap terms. A cancellation does not revoke the allowance.

Use `evm-allowance NAME PORT ID CONTRACT SPENDER` to check how many base units a spender may use from this profile. Give the saved token ID and full contract address, then a nonzero spender address. Ethereum reads at the synced block. HyperEVM reads at or after that block (`observation.lower_bound` is true). Sync again if the Ethereum head has moved.

`sigmoid-wallet --db FILE evm-allowances NAME` and `sigmoid-view --db FILE evm-allowances NAME` return the same saved JSON without a node. `unlimited` means the amount is 2²⁵⁶ − 1. `stale` means the saved block hash differs from the latest account sync. Repeat the read to refresh that spender. The wallet knows only the spenders you asked about. It does not search past approvals.

Refresh the token after `evm-sync`. Ethereum requires the same block for both commands. HyperEVM uses the saved account block as the lower bound for the token read. Use `evm-token-prepare NAME PORT PLAN ASSET TO UNITS PRIORITY MAX_FEE_PER_GAS GAS_BUDGET` with hex quantities. Take the output to the offline signer. Use `evm-submit` and `evm-status` as for native transfers. Simulation must return ABI `true` at preparation and before submission with the saved gas limit. A successful receipt confirms execution. Refresh balances to check the transfer.

To grant or revoke access, refresh the account and token, then run `sigmoid-wallet --db FILE evm-approve NAME PORT PLAN ID CONTRACT SPENDER UNITS PRIORITY MAX_FEE_PER_GAS GAS_BUDGET`. Give `UNITS` in **decimal base units** and the fees and budget in hex. Use `0` to revoke. The wallet refuses unlimited grants, a zero spender and an unchanged amount. To replace a nonzero amount, revoke first, verify zero, then refresh and prepare a new grant.

Take `result.payload` from the JSON response to the offline signer. Check the contract, spender and amount. Submit the signed bytes with `evm-submit PLAN PORT`. If the allowance has changed or the simulation does not return exactly `true`, the wallet refuses to send. The spender can still use the old allowance before the transaction lands.

Run `evm-status PLAN PORT` and check the allowance separately from the receipt. `sigmoid-view --db FILE outcome PLAN` and `payments NAME` show the last check in `allowance`. Only `status: "set"` means the transaction succeeded and the observed amount matched the target. A later spend can change it again. Balance previews are unavailable.

To speed up a grant or revocation, name the original plan in `evm-speed-up`. The wallet checks that the allowance has not changed and repeats the simulation at the original gas limit. Review and sign the new `approve:0x` request offline. To try to stop the change, use `evm-cancel`. A cancellation sends zero to yourself. It does not revoke an existing allowance. Check `evm-status` to see which plan won.

## Solana payments

Import the public fee-payer profile into a new database to restore it. Use a loopback RPC node for the profile's cluster. The wallet checks the [Solana SDK genesis hash](https://github.com/anza-xyz/solana-sdk/blob/master/cluster-type/src/lib.rs).

```sh
./sigmoid-wallet --db public.db import payer "$PUBLIC_PROFILE" && \
  ./sigmoid-wallet --db public.db sol-sync payer 8899 100 && \
  ./sigmoid-wallet --db public.db sol-show payer
```

Sync records finalized lamports, the recent blockhash and its last valid block height. It replaces the latest 1–1000 signatures. A full page or a node missing the first block gives incomplete history.

Supply the trusted blockhash from the selected cluster. The last two numbers are the payment and maximum fee in lamports. The wallet simulates without replacing the blockhash. Take the unsigned base64 transaction to the offline signer. Review it with the same network and `--blockhash`.

```sh
./sigmoid-wallet --db public.db sol-prepare payer 8899 rent "$TO" 1000000 5000 "$BLOCKHASH"
```

To pay several people in one transaction, replace `RECIPIENT LAMPORTS` with `--batch FILE`. Use the Bitcoin batch CSV rules above, but enter **SOL** with up to nine decimal places. The fee cap stays in lamports. A repeated address shares one account, but each line is a separate transfer. Identical payments need distinct, nonempty references. References stay in the wallet and are not signed.

```sh
printf 'address,amount,reference\n%s,0.002,invoice A\n%s,0.003,invoice B\n' "$TO" "$OTHER" > payments.csv
./sigmoid-wallet --db public.db sol-prepare payer 8899 payroll --batch payments.csv 5000 "$BLOCKHASH"
./sigmoid-view --db public.db reconcile payroll
```

The signed transaction must fit in 1,232 bytes. It uses 166 bytes plus 32 per distinct recipient and 17 per row. Both compute options together add 52 bytes. That allows 21 distinct recipients (20 with options), or 60 rows to one address (57 with options). The signer shows each transfer in file order and the total. Check both before approving. Preview combines balance changes by address. All transfers succeed or all fail, though a failed transaction can still cost a network fee. Run `sol-status` before `reconcile` to update the saved status for every row.

For either `sol-prepare` or `sol-token-prepare`, append `--compute-unit-limit UNITS --compute-unit-price MICRO_LAMPORTS` after the blockhash. Supply both options in that order or omit both. The limit is 1 to 1,400,000 units. The price is an unsigned 64-bit integer in micro-lamports per unit. The wallet does not estimate a price. For example, `--compute-unit-limit 200000 --compute-unit-price 6` adds 2 lamports. Set the fee cap to at least 5,002 lamports for this example without account creation.

The wallet shows the priority fee, rent bound and total fee bound in lamports. The cap and available SOL must cover 5,000 lamports for the signature plus both charges. A lower RPC quote does not reduce the bound. The wallet refuses a quote above the signature and priority fee bound.

Run `./sigmoid-wallet --db public.db sol-preview rent 8899` to simulate the saved SOL or classic SPL plan `rent` without signing, sending or changing it. Read `status` in the JSON line. `complete` covers every requested balance. `partial` lists gaps in `missing`. `failed` means the payment failed in simulation. `unavailable` means the wallet could not get a reliable simulation, for example after the blockhash expired. All four exit successfully if the wallet saves the report.

`changes` shows base units at the simulation slot. Token rows identify the owner and mint. The payer's `after` and `delta` exclude the quoted network fee but include any rent paid to create a token account. `fee.max` bounds the signature and priority fees in lamports. Balances can change before submission.

Submit only the signed base64 transaction. The wallet verifies the fee-payer signature locally and compares the entire message with the saved plan. Status queries never send transactions.

```sh
./sigmoid-wallet --db public.db sol-submit rent 8899 < signed.base64 && \
  ./sigmoid-wallet --db public.db sol-status rent 8899
```

After a lost reply, check status by signature. A missing transaction can be submitted again with the same bytes while its blockhash is valid. An expired transaction needs a new blockhash and fresh approval.

Use `sol-token NAME PORT ID MINT TOKEN_ACCOUNT` to track one classic SPL account. `sol-token-show NAME ID` shows its last finalized balance in base units. The ID pins the cluster, mint, account and decimals. The account must belong to the profile. Symbols and names are ignored. Token-2022 is not supported.

For offline SPL signing, use `spl:` before the base64 unsigned transaction. The signer checks a single classic `TransferChecked` and derives both associated token addresses. The message includes the recipient owner as a read-only key. Check the mint, owner, decimals and base units. Account state still requires an online check.

After `sol-sync` and `sol-token`, run `sol-token-prepare NAME PORT PLAN ASSET RECIPIENT_OWNER UNITS FEE_CAP BLOCKHASH`. The payer must use its existing associated token account. If the finalized lookup returns `null` for the recipient account, the wallet adds `CreateIdempotent` and budgets another 2,039,280 lamports. This instruction also works if another payer creates that account first. A missing or malformed reply stops preparation. Use integer base units and a lamport fee cap. Sign offline, then use `sol-submit` and `sol-status`. The wallet checks finalized account ownership, mint precision and simulation again before sending. Account state can still change before execution.

### Track a Solana nonce account

The command line can use an existing nonce account. Create it separately. The payer must be the nonce authority. The rent-exempt minimum stays locked while the account is open. The authority can withdraw the funds by closing it.

To try account creation on a disposable local validator, use a funded test keypair in `funder.json`, a fresh account keypair in `nonce.json` and the payer's public address in `PAYER`:

```sh
solana --url http://127.0.0.1:8899 --keypair funder.json create-nonce-account nonce.json 0.01 --nonce-authority "$PAYER"
solana-keygen pubkey nonce.json
```

A test validator has its own genesis. The wallet rejects it. To register an account on the profile's cluster, set `ADDRESS` to its public address and use a loopback node for that cluster:

```sh
./sigmoid-wallet --db public.db sol-nonce payer 8899 work "$ADDRESS"
./sigmoid-wallet --db public.db sol-nonce-show payer work
./sigmoid-view --db public.db sol-nonce-show payer work
```

Repeat `sol-nonce NAME PORT ID ADDRESS` to refresh. The ID pins the address. Only a newer finalized slot replaces the saved observation. Each account can belong to one profile per cluster in a database, even if two profiles share the same payer. Both reads show saved data, which may have changed on chain. After restoring a profile from its public export, register the account again.

After `sol-sync`, use `nonce:ID` instead of the blockhash for one SOL or classic SPL payment. For SPL, track the token first. The wallet checks the finalized nonce, payer authority and recipient, simulates the payment without replacing the nonce and reserves that value for this plan. Batches, `sol-preview`, the desktop and the agent server do not support this mode.

```sh
./sigmoid-wallet --db public.db sol-prepare payer 8899 delayed "$TO" 1000000 5000 nonce:work > durable.txt
```

Independently verify the printed network, `--nonce` account and `--nonce-value` before signing offline. Keep the `nonce:` or `nonce:spl:` prefix on the unsigned transaction. Submit the signed base64 without a prefix:

```sh
./sigmoid-wallet --db public.db sol-submit delayed 8899 < signed.base64
./sigmoid-wallet --db public.db sol-status delayed 8899
```

After a lost reply, run `sol-status`. If it reports `missing`, retry `sol-submit` with the same file. The wallet checks the finalized nonce before searching signature history. It never substitutes a new value. A finalized failure also consumes the nonce and charges the fee. `nonce-stale` means the node is behind the last saved slot. Check again with a current node. `nonce-blocked` means the account is missing, invalid or no longer controlled by the payer. The wallet keeps the reservation. Check the account before retrying. `nonce-unavailable` means the transaction can no longer execute with the observed account, but the node may lack its history. **Check balances or another node before paying again.**

To abandon a plan before the wallet records a signed transaction, run `./sigmoid-wallet --db public.db sol-nonce-release delayed`. This removes the plan and frees its reservation. It does not cancel an offline signature. Two transactions using the same nonce account and value cannot both execute, but either could win. Do not reuse a value if someone could submit the old payment and you need to prevent it.

## HyperCore spot payments

Use a `hype` profile and a loopback proxy for the selected Hyperliquid network. The wallet checks the HYPE token ID and eight decimal places before reading the spot balance and subtracting holds.

```sh
./sigmoid-wallet --db public.db hyper-sync alice 8080 0 && \
  ./sigmoid-wallet --db public.db hyper-show alice
```

The last argument is the start time in milliseconds. A nonzero start or a full 2,000-row response marks the spot transfer history incomplete. To rebuild, import the public profile into a new database and sync again.

Prepare a `spotSend` using the current system time in milliseconds. Use a lowercase destination and at most eight decimal places. The wallet rechecks available HYPE and allows one outstanding spot payment per sender and network.

```sh
./sigmoid-wallet --db public.db hyper-prepare alice 8080 rent "$TO" 1.23456789
```

Take the JSON action to the offline `hype` signer. Check the network, recipient, amount and nonce before approval.

Use `hyper-submit` for the signed exchange request. `hyper-status` checks the ledger without sending. The wallet records the attempt before posting. A retry does not post a second time.

```sh
./sigmoid-wallet --db public.db hyper-submit rent 8080 < signed.json && \
  ./sigmoid-wallet --db public.db hyper-status rent 8080
```

An exchange acknowledgment is not confirmation. A matching spot transfer must have the saved nonce, sender, recipient and exact HYPE amount. A lost or duplicate reply stays ambiguous without that evidence.

## Test

Run `bend PROOF.bend --verdict` for the approval laws. [CI](.github/workflows/proofs.yml) requires `ALL PROOFS CHECK` for each `PROOF.bend` and `*-proof.bend` at the root and one directory below it, including `wallet/`. It uses a 6144 KiB stack. CI also builds `sigmoid-wallet` in a separate directory without signer sources or signing effects.

The proofs cover decimal amounts, recipient recovery, normalized hex, canonical Base64 and unique decoded spotSend fields. They check BIP32 and SLIP10 requests from a seed and parsed path, and how the wallet uses the replies. The wallet still trusts the native cryptography, mnemonic-to-seed conversion, JSON syntax and escape decoding, and terminal IO.

Failed validation stops the next IO operation. The approval gate selects the signing callback only for a valid frame and a matching code. Using a code for a different accepted request requires equal digests for distinct byte sequences. This does not prove collision resistance or human consent.

CI also runs the native CLI through a pseudo-terminal with public test phrases. The tests derive accounts independently and check signatures with embit, eth-account, solders and the Hyperliquid Python SDK. These checks use offline fixtures, not funded accounts. To run them locally with Python 3.12:

```sh
bend sigmoid.bend -o sigmoid && \
  bend wallet.bend -o sigmoid-wallet && \
  bend view.bend -o sigmoid-view && \
  bend mcp.bend -o sigmoid-mcp && \
  bend connect.bend -o sigmoid-connect && \
  npm ci --prefix connect-test --ignore-scripts --no-audit --no-fund && \
  bend usage-check.bend -o usage-check && \
  bend gate-check.bend -o gate-check && \
  python3.12 -m venv /tmp/sigmoid-tests && \
  /tmp/sigmoid-tests/bin/pip install -r requirements-test.txt && \
  /tmp/sigmoid-tests/bin/python -m unittest check test_*.py
```

CI runs `rpc_check`, `evm_check`, `sol_check` and `hyper_check` against local replay servers. These tests cover failures such as stale metadata and lost replies. HyperCore uses replayed responses, not a live exchange.

The [EVM tests](anvil_check.py) compare native and ERC-20 previews with payments mined by Anvil and Reth. The [Agave tests](validator_check.py) exercise SOL and classic SPL payments. They check signed transactions, receipts and balances on disposable chains. The Solana test bridge supplies the expected devnet identity because the validator creates a fresh genesis. No test sends funds to a public network.

On an Apple silicon Mac with Anvil 1.5.1 on `PATH`, run the EVM checks with [Reth 2.12.1](https://github.com/paradigmxyz/reth/releases/tag/v2.12.1):

```sh
tools=$(mktemp -d) && \
  curl -fsSL https://github.com/paradigmxyz/reth/releases/download/v2.12.1/reth-v2.12.1-aarch64-apple-darwin.tar.gz -o "$tools/reth.tar.gz" && \
  echo "d876d37d6f174eb6e93ec759e849bbdbe91fc3e7bacdd88b6e795452f388a975  $tools/reth.tar.gz" | shasum -a 256 -c - && \
  tar -xzf "$tools/reth.tar.gz" -C "$tools" reth && \
  bash uniswap-test.sh "$tools" && \
  RUNNER_TEMP="$tools" PATH="$tools:$PATH" /tmp/sigmoid-tests/bin/python -m unittest anvil_check
```

For an end-to-end Bitcoin test, put Bitcoin Core 30.2 binaries and `jq` on PATH:

```sh
./core-test.sh regtest && \
  ./core-test.sh private-signet
```

Both modes start disconnected nodes and check signed BIP84 and BIP86 spends. Only disposable regtest submits transactions. It checks preparation, offline approval, lost replies, fee replacement, confirmation, rollback and recovery in fresh databases. Private signet stops at mempool acceptance. CI runs both modes with only loopback enabled. For a funded public signet wallet, see `./core-test.sh --help`.

The [desktop tests](desktop/src/tests.rs) render the real view with disposable wallets and a local Bitcoin Core test server. Build `sigmoid-wallet` and `sigmoid-view` first, then run `cargo test --locked` in `desktop`. CI also checks the [dependency policy](desktop/deny.toml), builds the macOS app, [inspects the bundle](desktop/inspect_bundle.py) and tests the signed helpers.

## Adding a chain

`sigmoid.bend` routes the command and checks the selected network before reading secrets. `keys.bend` validates the mnemonic and exposes cryptographic operations. Ethereum and Hyperliquid share `evm/account.bend` and the EIP-1559 codec. HyperCore actions, Solana transactions and Bitcoin PSBTs each have separate decoders and signing rules.

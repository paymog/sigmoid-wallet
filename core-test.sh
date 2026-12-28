#!/usr/bin/env bash
set -euo pipefail

usage() {
    cat <<'EOF'
Usage:
  CORE_BIN=/path/to/core/bin ./core-test.sh [regtest|private-signet]
  CORE_BIN=/path/to/core/bin CORE_SIGNET_DATADIR=/path/to/data \
    ./core-test.sh signet WPKH_WALLET [TR_WALLET]

Local modes mine on an isolated node and delete its temporary wallets on exit.
Signet mode needs a running local Core node (CORE_SIGNET_RPCPORT defaults to 38332).
Load an existing descriptor wallet with private keys disabled. Fund the first
receive addresses at m/84'/1'/0'/0/0 and m/86'/1'/0'/0/0 for the public fixture.
Each address needs a confirmed UTXO of at least 2,000 sats. If you use one wallet
for both ranges, pass its name once. This mode does not import, mine or broadcast.

Requires Python 3, jq and a built sigmoid binary next to this script.
Omit CORE_BIN to use the Bitcoin Core binaries on PATH.
EOF
}

die() { printf '%s\n' "$*" >&2; exit 1; }

mode=${1:-regtest}
case "$mode" in
    -h|--help) usage; exit 0 ;;
    regtest|private-signet) [ "$#" -le 1 ] || { usage >&2; exit 2; } ;;
    signet) [ "$#" -ge 2 ] && [ "$#" -le 3 ] || { usage >&2; exit 2; } ;;
    *) usage >&2; exit 2 ;;
esac

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
[ -x ./sigmoid ] || die 'Build the sigmoid binary first.'
command -v jq >/dev/null || die 'Install jq first.'
cli=${CORE_BIN:+"$CORE_BIN/"}bitcoin-cli
command -v "$cli" >/dev/null || die 'Set CORE_BIN to the Bitcoin Core bin directory.'
signer() {
    local command=$1
    shift
    python3 check.py btc "$command" --network "$network" "$@"
}

network=$mode
wallet84=${2:-sigmoid-watch}
wallet86=${3:-$wallet84}
if [ "$mode" = signet ]; then
    : "${CORE_SIGNET_DATADIR:?Set CORE_SIGNET_DATADIR to the running signet node data directory.}"
    rpc_args=(-signet -datadir="$CORE_SIGNET_DATADIR" -conf=/dev/null -rpcconnect=127.0.0.1 -rpcport="${CORE_SIGNET_RPCPORT:-38332}")
else
    daemon=${CORE_BIN:+"$CORE_BIN/"}bitcoind
    command -v "$daemon" >/dev/null || die 'Set CORE_BIN to the Bitcoin Core bin directory.'
    port=$(python3 -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])')
    node_dir=$(mktemp -d "${TMPDIR:-/tmp}/sigmoid-core.XXXXXX")
    cleanup() {
        status=$?
        if [ -n "${node_pid:-}" ]; then
            "$cli" "${rpc_args[@]}" stop >/dev/null 2>&1 || true
            wait "$node_pid" 2>/dev/null || true
        fi
        if [ "$status" -ne 0 ]; then
            tail -n 20 "$node_dir/node.log" >&2
        fi
        rm -rf -- "$node_dir"
    }
    trap cleanup EXIT
    trap 'exit 130' INT
    trap 'exit 143' TERM
    node_options=()
    if [ "$mode" = private-signet ]; then
        network=signet
        node_options=(-signetchallenge=51)
    else
        mkdir "$node_dir/wallets"
        node_options=(-prune=1 -fastprune -walletdir="$node_dir/wallets")
    fi
    rpc_args=("-$network" -datadir="$node_dir" -conf=/dev/null -rpcport="$port")
    "$daemon" "${rpc_args[@]}" "${node_options[@]}" -server=1 -networkactive=0 \
        -listen=0 -dnsseed=0 -fixedseeds=0 -printtoconsole=1 >"$node_dir/node.log" 2>&1 &
    node_pid=$!
    "$cli" "${rpc_args[@]}" -rpcwait -rpcwaittimeout=10 getblockcount >/dev/null
fi

rpc() { "$cli" "${rpc_args[@]}" "$@"; }
wallet_rpc() { local wallet=$1; shift; rpc "-rpcwallet=$wallet" "$@"; }
require_watch_wallet() {
    wallet_rpc "$1" getwalletinfo | jq -e '.descriptors and (.private_keys_enabled == false)' >/dev/null ||
        die "Wallet '$1' must be a loaded descriptor wallet with private keys disabled."
}

if [ "$mode" != signet ]; then
    ./sigmoid-wallet btc check --network "$network" --port "$port" --cookie "$node_dir/$network/.cookie"
    ./sigmoid-wallet btc fees --network "$network" --port "$port" --cookie "$node_dir/$network/.cookie" --rate 2
    rpc -named createwallet wallet_name="$wallet84" disable_private_keys=true blank=true >/dev/null
    rpc createwallet sigmoid-miner >/dev/null
    miner=$(wallet_rpc sigmoid-miner getnewaddress)
fi
require_watch_wallet "$wallet84"
if [ "$wallet86" != "$wallet84" ]; then
    require_watch_wallet "$wallet86"
fi

account() {
    local purpose=$1 kind=$2 path export_text receive change desc branch index expected
    path="m/$purpose'/1'/0'"
    export_text=$(signer xpub --path "$path")
    receive=$(sed -n '2p' <<<"$export_text")
    change=$(sed -n '3p' <<<"$export_text")
    for branch in 0 1; do
        desc=$receive
        if [ "$branch" = 1 ]; then desc=$change; fi
        for index in 0 7; do
            expected=$(rpc deriveaddresses "$desc" "[$index,$index]" | jq -er '.[0]')
            [ "$expected" = "$(signer address --path "$path/$branch/$index")" ] || die "Wrong $kind branch $branch index $index."
        done
    done
    if [ "$mode" != signet ]; then
        ./sigmoid-wallet --db "$node_dir/public.db" import-btc "$kind" --network "$network" \
            --port "$port" --cookie "$node_dir/$network/.cookie" "$receive" "$change" >&2 || die "Descriptor import failed"
        python3 cursor_check.py "$node_dir/public.db" "$kind" "$network" "$port" "$node_dir/$network/.cookie" "$receive" "$change" || die "Cursor check failed"
    fi
    printf '%s\n' "$receive"
}

first_address() {
    local purpose=$1 desc=$2 address expected
    address=$(signer address --path "m/$purpose'/1'/0'/0/0")
    expected=$(rpc deriveaddresses "$desc" '[0,0]' | jq -er '.[0]')
    [ "$address" = "$expected" ] || die "sigmoid and Core derived different BIP$purpose receive addresses."
    printf '%s\n' "$address"
}

wpkh=$(account 84 wpkh)
tr=$(account 86 tr)
if [ "$mode" != signet ]; then
    python3 multisig_check.py "$node_dir/public.db" "$network" "$port" "$node_dir/$network/.cookie" || die "Multisig import check failed"
fi
wpkh_address=$(first_address 84 "$wpkh")
tr_address=$(first_address 86 "$tr")

if [ "$mode" != signet ]; then
    imports=$(jq -nc --arg wpkh "$wpkh" --arg tr "$tr" \
        '[$wpkh, $tr] | map({desc: ., timestamp: "now", active: true, range: [0, 1]})')
    wallet_rpc "$wallet84" importdescriptors "$imports" |
        jq -e 'all(.[]; .success or error(.error.message))' >/dev/null
    mine() {
        rpc -rpcclienttimeout=180 generatetoaddress "$1" "$2" 2000000000 |
            jq -e --argjson count "$1" 'length == $count' >/dev/null || die "Could not mine $1 blocks."
    }
    mine 1 "$wpkh_address"
    mine 1 "$tr_address"
    mine 100 "$miner"
fi

# Newer Core releases default to PSBT v2. Older versions have no version argument.
versions=()
if [[ $(rpc help walletcreatefundedpsbt) == *psbt_version* ]]; then
    versions=(2 0)
fi

check_spend() {
    local kind=$1 wallet=$2 change=$3 inputs destination outputs options psbt code signed raw result pending
    inputs=$(wallet_rpc "$wallet" listunspent 1 9999999 "[\"$change\"]" false '{"minimumAmount":0.00002}' |
        jq -ce 'max_by(.amount) // empty | [{txid, vout}]') ||
        die "No confirmed $kind coin found in '$wallet' at $change."
    destination=$change
    if [ "$mode" != signet ]; then
        destination=$miner
    fi
    outputs=$(jq -nc --arg address "$destination" '[{($address): 0.00001}]')
    # Use the same owned address for change to avoid reserving an address in the signet wallet.
    if [ "$mode" = regtest ] && [ "$kind" = P2WPKH ]; then
        change=$(signer address --path "m/84'/1'/0'/1/2")
    fi
    options=$(jq -nc --arg address "$change" '{add_inputs: false, fee_rate: 2, change_address: $address}')
    psbt=$(wallet_rpc "$wallet" walletcreatefundedpsbt "$inputs" "$outputs" 0 "$options" true ${versions[@]+"${versions[@]}"} | jq -er '.psbt')
    code=$(printf '%s\n' "$psbt" | signer review)
    signed=$(printf '%s\n' "$psbt" | signer sign --approve "$code")
    raw=$(printf '%s\n' "$signed" | rpc -stdin finalizepsbt |
        jq -er 'if .complete then .hex else error("Core could not finalize the signed PSBT") end')
    result=$(jq -nc --arg raw "$raw" '[$raw]' | rpc -stdin testmempoolaccept)
    jq -e '.[0].allowed == true' <<<"$result" >/dev/null || die "$kind: Core rejected the spend: $result"
    printf '%s %s: testmempoolaccept allowed the signed transaction\n' "$mode" "$kind"
    if [ "$mode" = regtest ] && [ "$kind" = P2WPKH ]; then
        rpc sendrawtransaction "$raw" >/dev/null
        mine 1 "$(signer address --path "m/84'/1'/0'/0/2")"
        rpc -named createwallet wallet_name=sigmoid-scan disable_private_keys=true blank=true >/dev/null
        python3 discovery_check.py "$node_dir/public.db" "$port" "$node_dir/$network/.cookie"
        mine 1 "$miner"
        pending=$(wallet_rpc sigmoid-miner -named sendtoaddress address="$wpkh_address" amount=0.00001234 fee_rate=2)
        python3 ledger_check.py "$node_dir/public.db" "$port" "$node_dir/$network/.cookie" "$pending" \
            "$(signer address --path "m/84'/1'/0'/1/3")"
        python3 build_check.py "$node_dir/public.db"
        python3 prepare_check.py "$node_dir/public.db" "$port" "$node_dir/$network/.cookie" "$miner"
    fi
}

check_spend P2WPKH "$wallet84" "$wpkh_address"
check_spend P2TR "$wallet86" "$tr_address"
if [ "$mode" = regtest ]; then
    rpc -named createwallet wallet_name=sigmoid-tap disable_private_keys=true blank=true >/dev/null
    python3 preflight_check.py "$node_dir/public.db" "$port" "$node_dir/$network/.cookie" "$miner"
    export SIGMOID_TEST_ROOT="$node_dir" SIGMOID_TEST_PORT="$port"
    python3 broadcast_check.py "$node_dir/public.db" "$port" "$node_dir/$network/.cookie" "$miner"
    for kind in wpkh tr; do
        rpc -named createwallet wallet_name="restore-$kind" disable_private_keys=true blank=true >/dev/null
    done
    TMPDIR="$node_dir" python3 restore_check.py "$node_dir/public.db" "$port" "$node_dir/$network/.cookie"
    python3 batch_check.py "$node_dir/public.db" "$port" "$node_dir/$network/.cookie" "$miner"
    wallet_rpc sigmoid-miner -named sendtoaddress address="$wpkh_address" amount=0.001 fee_rate=2 >/dev/null
    mine 1 "$miner"
    python3 prepare_check.py race "$node_dir/public.db" "$port" "$node_dir/$network/.cookie" "$miner"
    python3 multisig_check.py spend "$node_dir/public.db" "$network" "$port" "$node_dir/$network/.cookie" "$miner" || die "Multisig funding check failed"

    public=(./sigmoid-wallet --db "$node_dir/pruned.db")
    node=(--network regtest --port "$port" --cookie "$node_dir/regtest/.cookie")
    watch=sigmoid-pruned
    rpc -named createwallet wallet_name="$watch" disable_private_keys=true blank=true >/dev/null
    pair=$(signer xpub --path "m/84'/1'/1'")
    receive=$(sed -n '2p' <<<"$pair")
    "${public[@]}" import-btc pruned "${node[@]}" "$receive" "$(sed -n '3p' <<<"$pair")"
    "${public[@]}" discover pruned "${node[@]}" "$watch" 0 6
    mine 1 "$(rpc deriveaddresses "$receive" '[0,0]' | jq -er '.[0]')"
    funding=$(rpc getblockcount)
    mine 550 "$miner"
    rpc pruneblockchain "$((funding + 250))" | jq -e --argjson height "$funding" '. >= $height' >/dev/null
    "${public[@]}" discover pruned "${node[@]}" "$watch" 0 3
    "${public[@]}" sync pruned "${node[@]}" "$watch" 0 3
    sats=$(wallet_rpc "$watch" listunspent 1 | jq -er 'map(.amount) | add * 100000000 | round | select(. > 0)')
    "${public[@]}" balance pruned | grep -Fx "Spendable: $sats sat"
    psbt=$("${public[@]}" prepare pruned "${node[@]}" prune-plan --rate 2 1000 "$miner" 0.0001)
    code=$(signer review <<<"$psbt")
    signed=$(signer sign --approve "$code" <<<"$psbt")
    raw=$("${public[@]}" preflight prune-plan "${node[@]}" <<<"$signed")
    txid=$("${public[@]}" broadcast prune-plan "${node[@]}" <<<"$raw")
    rpc getmempoolentry "$txid" >/dev/null

    refuse_pruned() {
        local error
        if error=$("${public[@]}" "$1" pruned "${node[@]}" "$watch" 0 "$2" 2>&1); then
            die 'Accepted an incomplete descriptor scan'
        fi
        [[ $error == *'pruned blocks'*'later birthday'*'unpruned node'* ]] || die "$error"
    }
    refuse_pruned discover 7
    rpc unloadwallet "$watch" >/dev/null
    mv "$node_dir/wallets/$watch" "$node_dir/old-wallet"
    rpc -named createwallet wallet_name="$watch" disable_private_keys=true blank=true >/dev/null
    refuse_pruned sync 3
    wallet_rpc "$watch" listdescriptors | jq -e '.descriptors | length > 0' >/dev/null
    refuse_pruned discover 3
fi

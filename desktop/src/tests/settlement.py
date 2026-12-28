"""Serve disposable loopback backends for the rendered payment tests."""
import base64
from contextlib import ExitStack
import json
import os
from pathlib import Path
import socket
import subprocess
import sys

from eth_abi import encode
from eth_utils import keccak
from solders.transaction import Transaction

from anvil_check import Anvil, ETH, TO, proxy
from check import BINARY, command
from hyper_check import Hyper
from sol_check import Solana

home = Path(sys.argv[1])
scenario = sys.argv[2]
db = home / 'wallet.db'
os.environ['SIGMOID_HOME'] = str(home / 'offline')


def core(stack):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = str(sock.getsockname()[1])
    args = ['-regtest', f'-datadir={home}', '-conf=/dev/null', f'-rpcport={port}']
    node = subprocess.Popen(['bitcoind', *args, '-server=1', '-networkactive=0', '-listen=0',
                             '-dnsseed=0', '-fixedseeds=0'], stdout=subprocess.DEVNULL)
    stack.callback(node.wait, 15)

    def rpc(*cmd):
        return subprocess.check_output(['bitcoin-cli', *args, *cmd], text=True).strip()

    rpc('-rpcwait', '-rpcwaittimeout=10', 'getblockcount')
    stack.callback(rpc, 'stop')
    rpc('-named', 'createwallet', 'wallet_name=watch', 'disable_private_keys=true', 'blank=true')
    rpc('createwallet', 'miner')
    dest = rpc('-rpcwallet=miner', 'getnewaddress')
    path = "m/84'/1'/0'"
    keys = command(['btc', 'xpub', '--network', 'regtest', '--path', path])
    assert not keys.returncode, keys.stderr
    receive, change = keys.stdout.decode().splitlines()[1:3]
    address = json.loads(rpc('deriveaddresses', receive, '[0,0]'))[0]
    cookie = home / 'regtest' / '.cookie'

    def run(op, *values):
        subprocess.check_output([BINARY.with_name('sigmoid-wallet'), '--db', db, op, 'payer',
                                 '--network', 'regtest', '--port', port, '--cookie', cookie, *values])

    run('import-btc', receive, change)
    rpc('generatetoaddress', '1', address)
    rpc('generatetoaddress', '100', dest)
    run('sync', 'watch', '0', '3')
    run('prepare', 'rent', '--rate', '2', '1000', dest, '0.0001')
    print(port, flush=True)
    for line in sys.stdin:
        if line.strip() == 'mine':
            rpc('generatetoaddress', '1', dest)
        print(len(json.loads(rpc('getrawmempool'))), flush=True)


def replay(stack):
    sent = []
    if scenario in ('sol', 'expired'):
        node = Solana()
        stack.callback(node.doCleanups)
        node.setUp()
        node.create('public')
        assert not node.sync().returncode
        result = node.prepare(10000)
        assert not result.returncode, result.stderr
        if scenario == 'expired':
            node.height += 1

        def respond(method, args):
            if method == 'getSignatureStatuses':
                return dict(value=[dict(err=None, confirmationStatus='finalized') if sent else None])
            if method == 'sendTransaction':
                sent.append(args[0])
                return str(Transaction.from_bytes(base64.b64decode(args[0])).signatures[0])
            return node.respond(method, args)

        node.server.respond = respond
        port = node.port
    elif scenario == 'core':
        node = Hyper()
        stack.callback(node.doCleanups)
        node.setUp()
        node.create('public')
        prepared = node.prepare(node.action['amount'])
        assert not prepared.returncode, prepared.stderr
        action = json.loads(prepared.stdout)
        node.reply = dict(status='ok', response=dict(type='default'))
        node.rows[0]['time'] = action['time'] + 1
        node.rows[0]['delta'].update(nonce=action['time'], amount=action['amount'])
        sent = node.posts
        port = node.port
    else:
        node = Anvil()
        stack.callback(node.doCleanups)
        node.start('eth', 'sepolia', 11155111)
        if scenario == 'allowances':
            node.approval_token()
            node.ok('evm-allowance', 'alice', node.port, 'usd', TO, '0x' + '11' * 20)
            for byte, amount in [('ab', 1234567), ('cd', 2**256 - 1)]:
                slot = keccak(encode(['address', 'address'], [ETH, '0x' + byte * 20]))
                node.rpc('anvil_setStorageAt', TO, '0x' + slot.hex(), f'0x{amount:064x}')
            node.approval_token()
        elif scenario in ('grant', 'noop'):
            node.approval_token('noop' if scenario == 'noop' else 'write')
            node.ok(*node.approve('grant', 1234567))
        else:
            node.ok(*node.prepare(value=100000))
        snapshot = node.rpc('evm_snapshot')

        evidence = ''

        def forward(method, *args):
            value = node.rpc(method, *args)
            if evidence == 'unknown' and method == 'eth_call':
                value = '0x'
            if evidence == 'failed' and method == 'eth_getTransactionReceipt':
                value['status'] = '0x0'
            if method == 'eth_sendRawTransaction':
                sent.append(value)
                if scenario == 'lost' and len(sent) == 1:
                    return None
            return {'result': value}

        port = stack.enter_context(proxy(forward))
    Path(node.args[1]).replace(db)
    print(port, flush=True)
    for line in sys.stdin:
        match line.strip():
            case 'mine':
                node.rpc('evm_mine')
            case 'fail':
                node.rpc('anvil_setCode', TO, '0x60006000fd')
                node.rpc('evm_mine')
            case 'unknown' | 'failed':
                evidence = line.strip()
            case 'reorg':
                assert node.rpc('evm_revert', snapshot)
                node.rpc('anvil_dropAllTransactions')
        print(len(sent), flush=True)


with ExitStack() as stack:
    if scenario in ('bump', 'child_fee'):
        core(stack)
    else:
        replay(stack)

import json
import os
from pathlib import Path
import sqlite3
import tempfile
import unittest
from unittest.mock import patch

from eth_abi import encode
from eth_account import Account
from eth_account.typed_transactions import TypedTransaction
from eth_utils import keccak
from hexbytes import HexBytes
import rlp

from check import PHRASE, command
from test_profiles import ETH, PATH
from test_results import view
from test_wallet import wallet


NETWORKS = [('eth', 'mainnet', 1), ('eth', 'sepolia', 11155111), ('hype', 'mainnet', 999),
            ('hype', 'testnet', 998), ('base', 'mainnet', 8453), ('base', 'sepolia', 84532)]
CONTRACT = '0x' + '12' * 20
RECIPIENT = '0x' + '44' * 20


def packet(chain_id, kind='', recipient=RECIPIENT):
    data = b''
    if kind:
        method = 'transfer' if kind == 'erc20' else 'approve'
        data = keccak(text=f'{method}(address,uint256)')[:4] + encode(['address', 'uint256'], [recipient, 42])
    tx = dict(type=2, chainId=chain_id, nonce=7, gas=80000, maxPriorityFeePerGas=1,
              maxFeePerGas=2, to=CONTRACT if kind else recipient, value=0 if kind else 42, data=data)
    signed = Account.from_mnemonic(PHRASE).sign_transaction(tx).raw_transaction
    raw = b'\x02' + rlp.encode(rlp.decode(signed[1:])[:9])
    return (kind + ':' if kind else '').encode() + b'0x' + raw.hex().encode(), signed


class Base(unittest.TestCase):
    def setUp(self):
        Account.enable_unaudited_hdwallet_features()
        self.home = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(patch.dict(os.environ, SIGMOID_HOME=str(self.home)))

    def ok(self, result):
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.strip().decode()

    def denied(self, result, reason):
        self.assertNotEqual(result.returncode, 0, result.stderr)
        self.assertFalse(result.stdout)
        self.assertIn(reason, result.stderr)

    def test_sign(self):
        for kind in ('', 'erc20', 'approve'):
            requests = []
            for chain, net, number in NETWORKS:
                args = [chain, 'review', '--network', net]
                data, expected = packet(number, kind)
                review = command(args, data)
                code = self.ok(review)
                requests.append((args, data, code))
                if chain != 'base':
                    continue
                with self.subTest(network=net, kind=kind):
                    self.assertEqual(self.ok(command(['base', 'address', '--network', net])), ETH)
                    self.assertIn(f'Base {net.title()} chain ID: {number}'.encode(), review.stderr)
                    self.assertIn(b'Execution fee bound: 160000 wei', review.stderr)
                    self.assertIn(b'L1 data fee', review.stderr)
                    self.assertNotIn(b'Total fee bound', review.stderr)
                    signed = HexBytes(self.ok(command(['base', 'sign', '--network', net, '--approve', code], data)))
                    self.assertEqual(TypedTransaction.from_bytes(signed).hash(), TypedTransaction.from_bytes(expected).hash())
                    self.assertEqual(Account.recover_transaction(signed), ETH)
                    self.assertEqual(signed, expected)
            for args, data, code in requests:
                for other, foreign, old in requests:
                    if other == args:
                        continue
                    with self.subTest(kind=kind, source=other, target=args):
                        self.denied(command(args, foreign), b'chain ID')
                        self.denied(command([args[0], 'sign', *args[2:], '--approve', old], data), b'Approval mismatch')

    def test_hypercore_address_is_ordinary_on_base(self):
        data, _ = packet(8453, recipient='0x' + '22' * 20)
        review = command(['base', 'review', '--network', 'mainnet'], data)
        self.ok(review)
        self.assertNotIn(b'HyperCore', review.stderr)
    def test_policy_and_usage(self):
        path = self.home / 'input'
        for chain, net, number in NETWORKS:
            scope = ('base' if chain == 'base' else 'evm') + f':{number}'
            rules = (f'version 1\nnetwork {scope}\nsigner {ETH}\nfee 160000\ncurrency -\n'
                     'fiat-payment -\nfiat-fee -\napprover -\n')
            for suffix in ['erc20:' + CONTRACT[2:], 'native']:
                rules += (f'asset {scope}:{suffix}\naction transfer\nrecipients any\npayment 42\n'
                          'daily 480042\nsecond -\n')
            path.write_text(rules)
            self.ok(command(['policy', 'enroll', str(path)]))
            if chain != 'base':
                continue
            for kind in ('', 'erc20', 'approve'):
                data, _ = packet(number, kind)
                code = self.ok(command([chain, 'review', '--network', net], data))
                self.ok(command([chain, 'sign', '--network', net, '--approve', code], data))
            usage = self.ok(command(['policy', 'usage', ETH]))
            self.assertIn(f'{scope}:native used 480042 ', usage)
            self.assertIn(f'{scope}:erc20:{CONTRACT[2:]} used 84 ', usage)
            self.assertIn('evm:1:native used 0 ', usage)
            self.assertIn('evm:999:native used 0 ', usage)

    def test_profiles(self):
        file = self.home / 'wallet.db'
        db = ['--db', str(file)]
        for chain, net, number in NETWORKS:
            name = f'p{number}'
            record = f'v1:{chain}:{net}:{ETH}:{PATH}'
            self.assertEqual(self.ok(wallet(*db, 'import', name, record)), record)
            self.assertEqual(self.ok(wallet(*db, 'select', name, chain, '--network', net)), ETH)
            for other, network, identity in NETWORKS:
                if number != identity:
                    self.denied(wallet(*db, 'select', name, other, '--network', network), b'No public profile')
        profiles = json.loads(self.ok(view(*db, 'list')))['result']['profiles']
        self.assertEqual({p['asset'] for p in profiles if p['chain'] == 'base'},
                         {'base:8453:native', 'base:84532:native'})
        with sqlite3.connect(file) as conn:
            self.assertEqual(conn.execute('SELECT count(*) FROM selected').fetchone(), (len(NETWORKS),))
            conn.execute('CREATE TABLE evm_plans(id TEXT PRIMARY KEY,name TEXT,sender TEXT,kind TEXT,fee_cap TEXT,state TEXT,raw TEXT)')
            conn.execute('INSERT INTO evm_plans VALUES (?,?,?,?,?,?,?)',
                         ('old', 'p8453', ETH.lower(), 'original', '0', 'prepared', packet(1)[0].decode()))
        csv = self.home / 'payments.csv'
        csv.write_text(f'address,amount,reference\n{RECIPIENT},0.001,first\n')
        before = file.read_bytes()
        for run, args in [(wallet, ['evm-allowances', 'p8453']), (view, ['review', 'old']),
                          (view, ['plan', 'old']), (view, ['evm-show', 'p8453'])]:
            result = run(*db, *args)
            self.assertEqual(result.returncode, 1, result)
            self.assertEqual(json.loads(result.stdout)['error']['code'], 'unsupported', result)
            self.assertEqual(file.read_bytes(), before)
        fees = ['0x1', '0x2', '0x100000']
        for args in [
            ['evm-sync', 'p8453', '1', '0x' + '00' * 32, '1'],
            ['evm-show', 'p84532'], ['evm-token-show', 'p8453', 'coin'],
            ['evm-token', 'p8453', '1', 'coin', CONTRACT, '18'],
            ['evm-allowance', 'p8453', '1', 'coin', CONTRACT, RECIPIENT],
            ['evm-prepare', 'p8453', '1', 'new', RECIPIENT, '0x1', *fees],
            ['evm-prepare', 'p84532', '1', 'new', '--batch', str(csv), *fees],
            ['evm-approve', 'p84532', '1', 'new', 'coin', CONTRACT, RECIPIENT, '42', *fees],
            ['evm-token-prepare', 'p8453', '1', 'new', 'coin', RECIPIENT, '0x1', *fees],
            ['evm-preview', 'old', '1'], ['evm-submit', 'old', '1'], ['evm-status', 'old', '1'],
            ['evm-cancel', 'old', '1', 'new', *fees], ['evm-speed-up', 'old', '1', 'new', *fees],
        ]:
            with self.subTest(command=args[0]):
                self.denied(wallet(*db, *args), b'Base supports public profiles and offline signing only')
                self.assertEqual(file.read_bytes(), before)

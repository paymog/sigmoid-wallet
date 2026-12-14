import base64
import json
import unittest

from embit import bip39
from eth_account import Account
from hyperliquid.utils.signing import sign_spot_transfer_action
from solders.hash import Hash
from solders.keypair import Keypair
from solders.message import MessageV0, to_bytes_versioned
from solders.pubkey import Pubkey
from solders.system_program import TransferParams, transfer
from solders.transaction import VersionedTransaction

from check import PHRASE, invoke
from test_eth import FIELDS, envelope, text
from test_hype import ACTION


class Interop(unittest.TestCase):
    password = 'TREZOR'

    def wallet(self, args, data=b''):
        result = invoke(args, data, passphrase=self.password)
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.strip().decode()

    def test_eip1559(self):
        Account.enable_unaudited_hdwallet_features()
        path = "m/44'/60'/1'/0/7"
        account = Account.from_mnemonic(PHRASE, self.password, path)
        for chain, chain_id, field in [('eth', 1, b'\x01'), ('hype', 999, b'\x82\x03\xe7')]:
            with self.subTest(chain=chain):
                args = ['--network', 'mainnet', '--path', path]
                self.assertEqual(self.wallet([chain, 'address', *args]), account.address)
                raw = text(envelope((field, *FIELDS[1:])))
                signed = self.wallet([chain, 'sign', *args], raw)
                expected = account.sign_transaction(dict(
                    type=2, chainId=chain_id, nonce=0, gas=21000, maxFeePerGas=30_000_000_000,
                    maxPriorityFeePerGas=2_000_000_000, to='0x' + '12' * 20, value=10**18,
                ))
                self.assertEqual(bytes.fromhex(signed.removeprefix('0x')), expected.raw_transaction)
                self.assertEqual(Account.recover_transaction(signed), account.address)

    def test_spot_send(self):
        Account.enable_unaudited_hdwallet_features()
        account = Account.from_mnemonic(PHRASE, self.password)
        for network in ('testnet', 'mainnet'):
            with self.subTest(network=network):
                action = ACTION.copy()
                if network == 'mainnet':
                    action['token'] = 'HYPE:0x0d01dc56dcaaca66ad901c959b4011ec'
                signature = sign_spot_transfer_action(account, action, network == 'mainnet')
                signed = self.wallet(['hype', 'sign', '--network', network], json.dumps(action).encode())
                self.assertEqual(json.loads(signed), dict(action=action, nonce=action['time'], signature=signature))

    def test_sol(self):
        path = "m/44'/501'/3'/0'"
        seed = bip39.mnemonic_to_seed(PHRASE, self.password)
        payer = Keypair.from_seed_and_derivation_path(seed, path)
        self.assertEqual(self.wallet(['sol', 'address', '--network', 'mainnet', '--path', path]), str(payer.pubkey()))
        blockhash = Hash.from_bytes(bytes(range(32)))
        ix = transfer(TransferParams(from_pubkey=payer.pubkey(), to_pubkey=Pubkey.from_bytes(bytes(range(32, 64))), lamports=42))
        msg = MessageV0.try_compile(payer.pubkey(), [ix], [], blockhash)
        unsigned = b'\x01' + bytes(64) + to_bytes_versioned(msg)
        signed = self.wallet(['sol', 'sign', '--network', 'mainnet', '--blockhash', str(blockhash), '--path', path],
                             base64.b64encode(unsigned))
        tx = VersionedTransaction.from_bytes(base64.b64decode(signed, validate=True))
        self.assertEqual(tx, VersionedTransaction(msg, [payer]))
        self.assertEqual(tx.verify_and_hash_message(), msg.hash())

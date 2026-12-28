import os
import subprocess
import unittest

from embit import script
from solders.pubkey import Pubkey

from check import BINARY, PHRASE, command


def wallet(*args):
    return subprocess.run([BINARY.with_name('sigmoid-wallet'), *args], start_new_session=True,
                          stdin=subprocess.DEVNULL, capture_output=True, timeout=40,
                          env=dict(os.environ, SIGMOID_MNEMONIC=PHRASE))


class PublicInspection(unittest.TestCase):
    def test_vault_usage(self):
        usage = b'evm-vault NAME PORT VAULT ASSET [AMOUNT]'
        self.assertIn(usage, wallet('--help').stdout)
        self.assertIn(usage, wallet('--db', ':memory:', 'evm-vault', 'alice').stderr)

        prepare = b'evm-vault-prepare NAME PORT PLAN VAULT ASSET deposit|redeem AMOUNT PRIORITY MAX_FEE_PER_GAS GAS_BUDGET'
        self.assertIn(prepare, wallet('--help').stdout)
        self.assertIn(prepare, wallet('--db', ':memory:', 'evm-vault-prepare', 'alice').stderr)

    def test_compute_options(self):
        for cmd, asset in [('sol-prepare', []), ('sol-token-prepare', ['coin'])]:
            for invalid in [('--compute-unit-price', '1'), ('--compute-unit-limit', '1'),
                            ('--compute-unit-limit', '1400001', '--compute-unit-price', '1'),
                            ('--compute-unit-limit', '1', '--compute-unit-price', str(2**64))]:
                with self.subTest(cmd=cmd, invalid=invalid):
                    result = wallet('--db', ':memory:', cmd, 'payer', '8899', 'plan', *asset,
                                    'owner', '1', '5000', 'block', *invalid)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertRegex(result.stderr, b'compute-unit-limit|compute units|Solana quantity')

    def test_signer_addresses(self):
        for chain, network, path, kind in [
            ('btc', 'mainnet', "m/84'/0'/0'/0/0", 'P2WPKH'),
            ('btc', 'signet', "m/86'/1'/0'/0/0", 'P2TR'),
            ('btc', 'regtest', "m/84'/1'/0'/0/0", 'P2WPKH'),
            ('sol', 'devnet', None, 'public-key'),
            ('sol', 'mainnet', None, 'public-key'),
            ('base', 'sepolia', None, 'EVM'), ('base', 'mainnet', None, 'EVM'),
            ('eth', 'sepolia', None, 'EVM'), ('eth', 'mainnet', None, 'EVM'),
            ('hype', 'testnet', None, 'EVM'), ('hype', 'mainnet', None, 'EVM'),
        ]:
            with self.subTest(chain=chain, network=network):
                opts = ['--network', network]
                result = command([chain, 'address', *opts, *(['--path', path] if path else [])])
                self.assertEqual(result.returncode, 0, result.stderr)
                address = result.stdout.decode().strip()
                inspected = wallet('inspect', chain, *opts, address)
                self.assertEqual(inspected.returncode, 0, inspected.stderr)
                if chain == 'btc':
                    payload = script.address_to_scriptpubkey(address).data.hex()
                elif chain == 'sol':
                    payload = bytes(Pubkey.from_string(address)).hex()
                else:
                    payload = address[2:].lower()
                self.assertEqual(inspected.stdout.decode().splitlines(),
                                 [f'{chain}:{network} {kind} {address}', payload])

    def test_rejects_private_or_malformed_input(self):
        for args in [('sign',), ('btc', 'review', '--network', 'mainnet'),
                     ('inspect', 'eth', '--network', 'mainnet', PHRASE),
                     ('inspect', 'eth', '--network', 'sepolia', '0x' + 'aa' * 32),
                     ('inspect', 'eth', '--network', 'devnet', '0x' + 'aa' * 20),
                     ('inspect', 'hype', '--network', 'mainnet', 'zz' + 'aa' * 20),
                     ('inspect', 'sol', '--network', 'mainnet', '1' * 64),
                     ('inspect', 'btc', '--network', 'mainnet', 'tb1qw0za5zsr6tggqwmnruzzg2a5pnkjlzau6p8jlm')]:
            with self.subTest(command=args[0]):
                result = wallet(*args)
                self.assertIn(result.returncode, (1, 2))
                self.assertFalse(result.stdout)
                self.assertNotIn(PHRASE.encode(), result.stderr)

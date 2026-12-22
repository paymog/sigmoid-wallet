import unittest

from eth_abi import encode
from eth_account import Account
from eth_utils import keccak
import rlp

from check import invoke, check_substitution
from test_profiles import ETH
from test_eth import HYPEREVM, SEPOLIA, check_policy


class ERC20(unittest.TestCase):
    def test_policy(self):
        for args, chain in [(SEPOLIA, 11155111), (HYPEREVM, 998)]:
            with self.subTest(chain=chain):
                check_policy(self, args, chain, bytes.fromhex('cd' * 20))

    def test_sign(self):
        contract = b'\x12' * 20
        recipient = b'\x22' * 20
        amount = 2**256 - 1
        data = keccak(text='transfer(address,uint256)')[:4] + encode(['address', 'uint256'], [recipient, amount])
        for chain, network, identity in [('eth', 'mainnet', 1), ('eth', 'sepolia', 11155111),
                                         ('hype', 'mainnet', 999), ('hype', 'testnet', 998)]:
            args = [chain, 'sign', '--network', network]
            fields = [identity, 1, 2, 3, 80000, contract, 0, data, []]

            def packet(index=7, value=data):
                changed = fields.copy()
                changed[index] = value
                return b'erc20:0x02' + rlp.encode(changed).hex().encode()

            native = b'0x02' + rlp.encode([identity, 1, 2, 3, 80000, contract, 0, b'', []]).hex().encode()
            check_substitution(self, args, native, packet())
            check_substitution(self, args, packet(), native)
            result = invoke(args, packet())
            self.assertEqual(result.returncode, 0, result.stderr)
            signed = bytes.fromhex(result.stdout.decode().strip()[2:])
            self.assertEqual(Account.recover_transaction(signed), ETH)
            self.assertEqual(rlp.decode(signed[1:])[:9], rlp.decode(rlp.encode(fields)))
            self.assertIn(b'Total fee bound: 240000 wei\n', result.stderr)
            self.assertNotIn(b'HyperCore', result.stderr)
            for value in (contract.hex(), recipient.hex(), str(amount), f'chain ID: {identity}'):
                self.assertIn(value.encode(), result.stderr)
            for index, replacement in [(5, recipient), (7, data[:16] + contract + data[36:]), (7, data[:-1] + b'\x01')]:
                check_substitution(self, args, packet(), packet(index, replacement))
            for bad in [packet()[6:], packet(0, 5), packet(6, 1), packet(8, [[contract, []]]),
                        packet(7, bytes.fromhex('095ea7b3') + data[4:]), packet(7, b'\0'*68),
                        packet(7, data[:4] + b'\x01' + data[5:]), packet(7, data[:-1]), packet(7, data+b'\0')]:
                refused = invoke(args, bad)
                self.assertNotEqual(refused.returncode, 0, bad)
                self.assertFalse(refused.stdout)

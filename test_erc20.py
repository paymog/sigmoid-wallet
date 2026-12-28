import unittest

from eth_abi import encode
from eth_account import Account
from eth_utils import keccak
import rlp

from check import command, invoke, check_substitution
from test_profiles import ETH
from test_eth import HYPEREVM, SEPOLIA, check_policy


class ERC20(unittest.TestCase):
    def test_policy(self):
        for args, chain in [(SEPOLIA, 11155111), (HYPEREVM, 998)]:
            with self.subTest(chain=chain):
                check_policy(self, args, chain, bytes.fromhex('cd' * 20))

    def test_approval_policy(self):
        for args, chain in [(SEPOLIA, 11155111), (HYPEREVM, 998)]:
            with self.subTest(chain=chain):
                check_policy(self, args, chain, bytes.fromhex('cd' * 20), approval=True)

    def test_approval(self):
        contract = b'\x12' * 20
        spender = bytes.fromhex('00' + 'ab' * 19)
        maximum = 2**256 - 1

        def call(amount, who=spender, method='approve'):
            return keccak(text=f'{method}(address,uint256)')[:4] + encode(['address', 'uint256'], [who, amount])

        data = call(maximum - 1)
        for chain, network, identity in [('eth', 'mainnet', 1), ('eth', 'sepolia', 11155111),
                                         ('hype', 'mainnet', 999), ('hype', 'testnet', 998)]:
            args = [chain, 'sign', '--network', network]
            fields = [identity, 1, 2, 3, 80000, contract, 0, data, []]

            def packet(index=7, value=data, prefix=b'approve:0x'):
                changed = fields.copy()
                changed[index] = value
                return prefix + b'02' + rlp.encode(changed).hex().encode()

            for units, action in [(maximum - 1, 'Grant'), (0, 'Revoke')]:
                request = packet(7, call(units))
                result = invoke(args, request)
                self.assertEqual(result.returncode, 0, result.stderr)
                signed = bytes.fromhex(result.stdout.decode().strip()[2:])
                self.assertEqual(Account.recover_transaction(signed), ETH)
                self.assertEqual(rlp.decode(signed[1:])[:9], rlp.decode(bytes.fromhex(request[12:].decode())))
                for line in [f'{action} ERC-20 allowance', f'chain ID: {identity}', f'ERC-20 contract: 0x{contract.hex()}',
                             f'Spender: 0x{spender.hex()}', f'Base units: {units}', 'Nonce: 1', 'Gas limit: 80000',
                             'Max priority fee: 2 wei/gas', 'Max fee: 3 wei/gas', 'Total fee bound: 240000 wei']:
                    self.assertIn((line + '\n').encode(), result.stderr)
                self.assertNotIn(b'Recipient:', result.stderr)

        transfer = call(maximum - 1, method='transfer')
        for i, change in [(1, 2), (2, 3), (3, 4), (4, 80001), (5, spender), (7, call(1)), (7, call(0)),
                          (7, call(maximum - 1, contract))]:
            check_substitution(self, args, packet(), packet(i, change))
        check_substitution(self, args, packet(), packet(7, transfer, b'erc20:0x'))
        code = command(['hype', 'review', '--network', 'testnet'], packet()).stdout.strip().decode()
        self.assertRegex(code, r'^[0-9a-f]{64}$')
        changed = command(['hype', 'sign', '--network', 'mainnet', '--approve', code], packet(0, 999))
        self.assertIn(b'Approval mismatch', changed.stderr)
        self.assertNotEqual(changed.returncode, 0)
        self.assertFalse(changed.stdout)
        for bad in [packet(prefix=b'erc20:0x'), packet(prefix=b'0x'), packet(7, transfer), packet(5, b''),
                    packet(6, 1), packet(8, [[contract, []]]), packet(0, 1), packet(3, 2**255),
                    packet(7, call(maximum)), packet(7, call(0, bytes(20))), packet(7, call(1, bytes(20))),
                    packet(7, data[:15] + b'\x01' + data[16:]), packet(7, data[:-1]), packet(7, data + b'\0'),
                    packet(7, data[:36] + (2**256).to_bytes(33))]:
            for result in (invoke(args, bad), command([*args, '--approve', code], bad)):
                self.assertNotEqual(result.returncode, 0, bad)
                self.assertFalse(result.stdout)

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

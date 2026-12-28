import json
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch


check = runpy.run_path('.github/check-capabilities.py')['check']


class Capabilities(unittest.TestCase):
    def setUp(self):
        self.data = json.loads(Path('capabilities.json').read_text())
        self.modes = self.data['modes']

    def test_released_inventory(self):
        check(self.data)

    def test_vote_is_required(self):
        self.data['interfaces']['cli-signer']['commands'].remove('vote')
        with self.assertRaisesRegex(SystemExit, 'wrong signer commands'):
            check(self.data)

    def test_unknown_mode(self):
        self.modes['solana-token2022'] = self.modes['solana-spl']
        with self.assertRaisesRegex(SystemExit, 'solana-token2022'):
            check(self.data)

    def test_missing_mode(self):
        del self.modes['bitcoin-hardware']
        with self.assertRaisesRegex(SystemExit, 'bitcoin-hardware'):
            check(self.data)

    def test_agent_cannot_sign(self):
        self.data['interfaces']['agent']['signs'] = True
        with self.assertRaisesRegex(SystemExit, 'agent'):
            check(self.data)

    def test_unsupported_claims(self):
        for path, value in [
            ('ethereum-erc20.safety.vault-review.evidence', 'evm/swap-review-proof.bend:reviewed'),
            ('base-erc20.safety.vault-signature.level', 'proved'),
            ('base-erc20.operations.vault-prepare', 'evm-token-prepare'),
            ('ethereum-erc20.safety.vault-settlement.level', 'proved'),
            ('hyperevm-erc20.safety.vault-difference.evidence', 'wallet/delta-proof.bend:reconstruct'),
            ('hyperevm-erc20.safety.vault-budget.evidence', 'evm/grant-proof.bend:approval_ceiling'),
            ('ethereum-erc20.safety.mainnet-swap-review.evidence', 'evm/policy-proof.bend:decided_token'),
            ('ethereum-erc20.safety.mainnet-swap-signature.level', 'proved'),
            ('ethereum-erc20.operations.mainnet-swap-prepare', 'evm-token-prepare'),
            ('ethereum-erc20.safety.mainnet-swap-classification.evidence', 'evm/swap-proof.bend:exact'),
            ('ethereum-erc20.safety.mainnet-swap-settlement.level', 'proved'),
            ('ethereum-native.safety.offline-review.evidence', 'evm/policy-proof.bend:removed'),
            ('ethereum-native.safety.offline-review.evidence', 'test_eth.py:test_sign'),
            ('ethereum-native.safety.spending-policy.evidence', 'test_routes.py:test_missing'),
            ('bitcoin-hardware.safety.spending-policy.level', 'tested'),
            ('bitcoin-hardware.safety.offline-review.evidence', 'VERIFICATION.md:Missing'),
            ('hypercore-spot.safety.simulation.level', 'proved'),
            ('solana-spl.operations.prepare', 'sol-prepare'),
            ('solana-spl.operations.replace', 'bump'),
            ('hyperevm-native.networks', ['sepolia']),
        ]:
            with self.subTest(path=path, value=value):
                mode, *fields, key = path.split('.')
                obj = self.modes[mode]
                for field in fields:
                    obj = obj[field]
                with patch.dict(obj, {key: value}), self.assertRaisesRegex(SystemExit, mode):
                    check(self.data)

    def test_view_interface(self):
        view = self.data['interfaces']['cli-view']
        for change in ({'asset': 'sigmoid-wallet'}, {'signs': True},
                       {'commands': view['commands'] + ['prepare']}, {'commands': view['commands'][1:]}):
            with self.subTest(change=change), patch.dict(view, change), self.assertRaisesRegex(SystemExit, 'cli-view'):
                check(self.data)

    def test_guarded_operations_are_wallet_only(self):
        for interface in ('cli-signer', 'cli-view', 'cli-wallet', 'cli-connect'):
            item = self.data['interfaces'][interface]
            for word in ('validate-return', 'submit-plan'):
                words = item['commands'].copy()
                if interface == 'cli-wallet':
                    words.remove(word)
                else:
                    words.append(word)
                with patch.dict(item, commands=words), self.assertRaisesRegex(SystemExit, interface):
                    check(self.data)

    def test_wrong_asset(self):
        self.data['interfaces']['cli-wallet']['asset'] = 'sigmoid'
        with self.assertRaisesRegex(SystemExit, 'cli-wallet'):
            check(self.data)

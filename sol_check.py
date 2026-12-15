from http.server import HTTPServer
from pathlib import Path
import tempfile
from threading import Thread
import unittest

from solders.hash import Hash
from solders.signature import Signature

from evm_check import Replay
from test_profiles import SOL
from test_wallet import wallet

DEV = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG'
MAIN = '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d'
BLOCK = str(Hash.from_bytes(bytes(range(32))))
SIGS = [str(Signature.from_bytes(bytes([n]) * 64)) for n in (1, 2)]


class Solana(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        server = self.server = HTTPServer(('127.0.0.1', 0), Replay)
        server.respond = self.respond
        server.calls = []
        Thread(target=server.serve_forever, args=(0.02,), daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        self.port = str(server.server_port)
        self.genesis = DEV
        self.first = 0
        self.balance = 2**64 - 1
        self.block = BLOCK
        self.signatures = [dict(signature=sig, slot=50-i, confirmationStatus='finalized',
                                err='AccountNotFound' if i else None) for i, sig in enumerate(SIGS)]

    def respond(self, method, args):
        if method == 'getSignaturesForAddress':
            return self.signatures[:args[1]['limit']]
        return {'getGenesisHash': self.genesis, 'getFirstAvailableBlock': self.first,
                'getBalance': dict(context=dict(slot=50), value=self.balance),
                'getLatestBlockhash': dict(context=dict(slot=50), value=dict(blockhash=self.block,
                    lastValidBlockHeight=190))}[method]

    def create(self, name, profile=SOL):
        self.args = ('--db', str(self.root / name))
        result = wallet(*self.args, 'import', 'payer', profile)
        self.assertEqual(result.returncode, 0, result.stderr)

    def sync(self, limit='3'):
        return wallet(*self.args, 'sol-sync', 'payer', self.port, limit)

    def test_restore(self):
        for net, self.genesis in [('mainnet', MAIN), ('devnet', DEV)]:
            for db in ('original', 'restore'):
                self.create(net + db, SOL.replace('devnet', net))
                result = self.sync()
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.decode().splitlines(), [f'Balance (lamports): {self.balance}',
                    f'Blockhash: {BLOCK}', 'Last valid block height: 190', 'Signature history: complete',
                    f'50 {SIGS[0]} ok', f'49 {SIGS[1]} failed'])
                self.assertEqual(wallet(*self.args, 'sol-show', 'payer').stdout, result.stdout)
        self.assertIn(('getSignaturesForAddress', [SOL.split(':')[3], {'commitment': 'finalized', 'limit': 3}]), self.server.calls)

    def test_coverage(self):
        self.create('partial')
        self.assertIn(b'history: incomplete', self.sync('2').stdout)
        self.first = 10
        partial = self.sync()
        self.assertIn(b'history: incomplete', partial.stdout)
        self.genesis = MAIN
        self.assertNotEqual(self.sync().returncode, 0)
        self.genesis = DEV
        self.balance += 1
        self.assertNotEqual(self.sync().returncode, 0)
        self.balance = 0
        self.block = SIGS[0]
        self.assertNotEqual(self.sync().returncode, 0)
        self.block = BLOCK
        self.signatures[1]['signature'] = BLOCK
        self.assertNotEqual(self.sync().returncode, 0)
        self.assertEqual(wallet(*self.args, 'sol-show', 'payer').stdout, partial.stdout)

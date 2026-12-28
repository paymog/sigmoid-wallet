import base64
from collections import defaultdict
from hashlib import sha256
import json
import os
from pathlib import Path
import select
import sqlite3
import subprocess
import tempfile
import threading
import time
import unittest
from urllib.parse import parse_qs, urlsplit

from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from cryptography.hazmat.primitives.kdf.hkdf import HKDF
from embit import base58
from websockets.exceptions import ConnectionClosed
from websockets.sync.server import serve

from check import BINARY
from test_profiles import ETH, PATH
from test_wallet import wallet

CONNECT = BINARY.with_name('sigmoid-connect')
CHAIN = 'eip155:11155111'
SEND = 'eth_sendTransaction'
TYPED = 'eth_signTypedData_v4'


def login(url, path):
    header, claims, signature = parse_qs(urlsplit(path).query)['auth'][0].split('.')
    decode = lambda s: base64.urlsafe_b64decode(s + '==')
    assert json.loads(decode(header)) == {'alg': 'EdDSA', 'typ': 'JWT'}
    payload = json.loads(decode(claims))
    key = base58.decode(payload['iss'].removeprefix('did:key:z'))
    assert key[:2] == b'\xed\x01'
    Ed25519PublicKey.from_public_bytes(key[2:]).verify(decode(signature), f'{header}.{claims}'.encode())
    assert payload['sub'] and payload['aud'] == url and payload['iat'] <= time.time() < payload['exp']


class Relay:
    def __init__(self):
        self.messages = defaultdict(list)
        self.clients = defaultdict(list)
        self.published = []
        self.errors = []
        self.wrong_topic = False
        self.raw = None
        self.batch = False
        self.close_after = False
        self.receipts = []
        self.server = serve(self.handle, '127.0.0.1', 0, close_timeout=1)
        self.url = f'ws://127.0.0.1:{self.server.socket.getsockname()[1]}'
        self.thread = threading.Thread(target=self.server.serve_forever)
        self.thread.start()

    def stop(self):
        self.server.shutdown()
        self.thread.join(3)
        if self.errors:
            raise self.errors[0]

    def delivery(self, topic, message, id):
        data = dict(topic='0' * 64 if self.wrong_topic else topic, message=message, publishedAt=int(time.time()*1000))
        return dict(jsonrpc='2.0', id=id, method='irn_subscription', params=dict(id='sub', data=data))

    def handle(self, ws):
        try:
            login(self.url, ws.request.path)
            pending = set()
            for frame in ws:
                rpc = json.loads(frame)
                if 'method' not in rpc:
                    if rpc.get('result') is True and rpc['id'] in pending:
                        pending.remove(rpc['id'])
                        self.receipts.append(rpc['id'])
                        if self.close_after and not pending:
                            return
                    continue
                method, p = rpc['method'], rpc['params']
                result = 'sub' if method == 'irn_subscribe' else True
                ws.send(json.dumps(dict(jsonrpc='2.0', id=rpc['id'], result=result)))
                if method == 'irn_subscribe':
                    topic = p['topic']
                    self.clients[topic].append(ws)
                    batch = [self.delivery(topic, msg, i) for i, msg in enumerate(self.messages.pop(topic, []), 100)]
                    pending.update(item['id'] for item in batch)
                    if self.raw:
                        ws.send(self.raw)
                        return
                    if self.batch and batch:
                        ws.send(json.dumps(batch))
                    else:
                        for item in batch:
                            ws.send(json.dumps(item))
                elif method == 'wc_proposeSession':
                    self.clients[p['pairingTopic']].append(ws)
                    self.messages[p['pairingTopic']].append(p['sessionProposal'])
                elif method == 'irn_publish':
                    self.published.append(p)
                    topic = p['topic']
                    peers = [peer for peer in self.clients[topic] if peer is not ws and peer.close_code is None]
                    if not peers:
                        self.messages[topic].append(p['message'])
                    for peer in peers:
                        peer.send(json.dumps(self.delivery(topic, p['message'], int(time.time()*1000000))))
                elif method != 'irn_unsubscribe':
                    raise AssertionError(method)
        except ConnectionClosed:
            pass
        except Exception as exc:
            self.errors.append(exc)


def seal(key, value):
    iv = os.urandom(12)
    raw = value if isinstance(value, bytes) else json.dumps(value).encode()
    return base64.b64encode(b'\0' + iv + ChaCha20Poly1305(key).encrypt(iv, raw, None)).decode()


def opened(key, message):
    raw = base64.b64decode(message)
    assert raw[0] == 0
    return json.loads(ChaCha20Poly1305(key).decrypt(raw[1:13], raw[13:], None))


def rpc(method, params, id=123):
    return dict(id=id, jsonrpc='2.0', method=method, params=params)


class Connect(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.store, self.db = self.root/'private', self.root/'wallet'
        self.assertEqual(wallet('--db', self.db, 'create', 'alice', 'eth', '--network', 'sepolia', ETH, '--path', PATH).returncode, 0)
        self.before = self.db.read_bytes()
        self.relay = Relay()
        self.addCleanup(self.relay.stop)
        self.pairkey = os.urandom(32)
        self.topic = sha256(self.pairkey).hexdigest()
        self.uri = f'wc:{self.topic}@2?relay-protocol=irn&symKey={self.pairkey.hex()}'
        self.peer = X25519PrivateKey.generate()
        self.until = int(time.time()) + 300
        self.secrets = [self.pairkey.hex(), self.peer.private_bytes_raw().hex(), 'privateProject']
        self.output = b''
        self.namespace = dict(chains=[CHAIN], methods=[SEND], events=[])
        self.proposal = rpc('wc_sessionPropose', dict(requiredNamespaces=dict(eip155=self.namespace),
            optionalNamespaces={}, relays=[dict(protocol='irn')], expiryTimestamp=self.until,
            proposer=dict(publicKey=self.peer.public_key().public_bytes_raw().hex(),
                          metadata=dict(name='Hello\n\x1b[2J', url='https://example.invalid', icons=['x'*200]))))

    def cli(self, *args, uri='', ok=True, relay=None):
        flags = [] if args == ('list',) else ['--relay', relay or self.relay.url, '--project', 'privateProject']
        proc = subprocess.run([CONNECT,self.store,*flags,*map(str,args)], input=uri.encode(), capture_output=True, timeout=18)
        self.output += proc.stdout + proc.stderr
        if self.store.exists() and self.store.stat().st_size:
            with sqlite3.connect(self.store) as db:
                self.secrets.extend(x for x, in db.execute('SELECT seed FROM identity UNION SELECT secret FROM sessions WHERE secret IS NOT NULL'))
        self.assertFalse(any(s.encode() in self.output or s.encode() in self.db.read_bytes() for s in self.secrets))
        self.assertEqual(self.before,self.db.read_bytes())
        self.assertEqual(proc.returncode == 0,ok,proc.stdout + proc.stderr)
        self.assertGreaterEqual(proc.returncode,0)
        return proc.stdout

    def pair(self):
        self.relay.messages[self.topic].append(seal(self.pairkey,self.proposal))
        out = self.cli('pair',uri=self.uri)
        self.assertIn(b'unverified',out)
        self.assertNotIn(b'\x1b',out)
        self.assertNotIn(b'x'*161,out)
        self.assertEqual(self.store.stat().st_mode & 0o777,0o600)

    def approve(self, choice=SEND):
        self.pair()
        self.cli('approve',1,self.db,'alice',choice,self.until)
        pub = opened(self.pairkey,self.relay.messages[self.topic].pop())['result']['responderPublicKey']
        secret = self.peer.exchange(X25519PublicKey.from_public_bytes(bytes.fromhex(pub)))
        self.key = HKDF(hashes.SHA256(),32,None,b'').derive(secret)
        self.secrets.append(self.key.hex())
        self.session = sha256(self.key).hexdigest()
        settle = opened(self.key,self.relay.messages[self.session].pop())
        self.assertEqual(settle['method'],'wc_sessionSettle')
        self.assertEqual(settle['params']['namespaces'],dict(eip155=dict(self.namespace,accounts=[CHAIN+':'+ETH.lower()])))

    def test_scope(self):
        self.approve()
        self.assertIn(b'active alice',self.cli('list'))
        def request(chain=CHAIN, sender=ETH, method=SEND, expiry=self.until):
            return rpc('wc_sessionRequest',dict(chainId=chain, request=dict(method=method,params=[{'from':sender}],expiryTimestamp=expiry)))
        typed = dict(method=TYPED, params=[ETH, '{}'], expiryTimestamp=self.until)
        self.relay.close_after = True
        for bad in [request(chain='eip155:1'),request(sender='0x'+'1'*40),request(method='eth_sign'),request(expiry=0),
                    rpc('wc_sessionRequest', dict(chainId=CHAIN, request=typed)),
                    rpc('wc_sessionUpdate',{}),rpc('wc_sessionExtend',{}),rpc('wc_sessionAuthenticate',{})]:
            self.relay.messages[self.session].append(seal(self.key,bad))
            self.cli('listen',1,2,ok=False)
        replay = seal(self.key,request())
        self.relay.messages[self.session].append(replay)
        self.assertIn(b'recorded',self.cli('listen',1,2))
        self.relay.messages[self.session].append(replay)
        self.cli('listen',1,2,ok=False)
        self.assertEqual(len(self.relay.receipts),11)
        self.assertEqual(len(self.relay.published),2)
        self.cli('revoke',1)
        self.assertEqual(opened(self.key,self.relay.messages[self.session].pop())['method'],'wc_sessionDelete')
        self.cli('listen',1,2,ok=False)
        self.cli('revoke',1,ok=False)
        self.assertEqual(len(self.relay.published),3)

    def test_invalid_pairing(self):
        self.db.chmod(0o600)
        proc = subprocess.run([CONNECT, self.db, 'list'], capture_output=True, timeout=5)
        self.assertGreater(proc.returncode, 0)
        self.assertEqual(self.db.read_bytes(), self.before)
        self.cli('pair', uri=self.uri, relay='ws://example.invalid', ok=False)
        self.cli('pair', uri=self.uri + '&symKey=' + self.pairkey.hex(), ok=False)
        self.cli('pair', uri=self.uri + '&expiryTimestamp=0', ok=False)
        self.cli('pair', uri=self.uri.replace(self.topic, '0' * 64), ok=False)
        self.cli('pair', uri=self.uri + 'x' * 1024, ok=False)
        self.store.chmod(0o644)
        self.cli('list', ok=False)
        self.store.chmod(0o600)
        self.assertIn(b'No sessions', self.cli('list'))

    def test_bad_envelopes(self):
        self.relay.close_after = True
        msg = seal(self.pairkey, self.proposal)
        raw = base64.b64decode(msg)
        for bad in [seal(os.urandom(32), self.proposal), base64.b64encode(b'\1' + raw[1:]).decode(),
                    base64.b64encode(raw[:-1] + bytes([raw[-1] ^ 1])).decode(), '!', seal(self.pairkey,b'{'),
                    seal(self.pairkey,b'{"id":1,' + json.dumps(self.proposal).encode()[1:])]:
            self.relay.messages[self.topic].append(bad)
            self.cli('pair', uri=self.uri, ok=False)
        self.relay.wrong_topic = True
        self.relay.messages[self.topic].append(msg)
        self.cli('pair', uri=self.uri, ok=False)
        self.relay.wrong_topic = False
        for self.relay.raw in ('{', 'x' * 65537):
            self.relay.messages[self.topic].append(msg)
            self.cli('pair', uri=self.uri, ok=False)
        self.assertIn(b'No sessions', self.cli('list'))

    def test_bad_proposals(self):
        self.relay.close_after = True
        params = self.proposal['params']
        for proposal in [dict(params, expiryTimestamp=0), dict(params, expiryTimestamp=2**256-1),
                         dict(params, proposer=dict(params['proposer'], publicKey='0'*64)),
                         dict(params, pairingTopic='0'*64), dict(params, requests={'authentication': []}),
                         dict(params, proposer=dict(params['proposer'], metadata=dict(name=self.pairkey.hex())))]:
            self.relay.messages[self.topic].append(seal(self.pairkey,rpc('wc_sessionPropose',proposal)))
            self.cli('pair', uri=self.uri, ok=False)
        self.assertIn(b'No sessions', self.cli('list'))

    def test_reject(self):
        self.pair()
        self.proposal['id'] = 999
        self.relay.messages[self.topic].append(seal(self.pairkey,self.proposal))
        self.cli('pair', uri=self.uri, ok=False)
        self.cli('approve',1,self.db,'alice','personal_sign',ok=False)
        self.cli('approve',1,self.db,'missing',SEND,ok=False)
        self.cli('approve',1,self.db,'alice',SEND,0,ok=False)
        self.cli('approve',1,self.db,'alice',SEND,self.until+604800,ok=False)
        self.cli('reject',1)
        self.cli('approve',1,self.db,'alice',SEND,ok=False)
        rejection = opened(self.pairkey,self.relay.messages[self.topic].pop())
        self.assertEqual((rejection['id'],rejection['error']['code']),(123,5000))
        self.assertEqual(len(self.relay.published),1)

    def test_wide_required(self):
        self.namespace['chains'].append('eip155:1')
        self.namespace['methods'].append(TYPED)
        self.pair()
        self.cli('approve',1,self.db,'alice',SEND)
        rejection = opened(self.pairkey,self.relay.messages[self.topic].pop())
        self.assertEqual(rejection['error']['code'],5100)
        self.assertIn(b'rejected',self.cli('list'))

    def test_optional_cannot_supply_another_chains_method(self):
        self.proposal['params']['optionalNamespaces'] = dict(eip155=dict(chains=['eip155:1'], methods=[TYPED], events=[]))
        self.pair()
        self.cli('approve',1,self.db,'alice',SEND+','+TYPED)
        self.assertEqual(opened(self.pairkey,self.relay.messages[self.topic].pop())['error']['code'],5101)

    def test_ungranted_required_event(self):
        self.namespace['events'].append('accountsChanged')
        self.pair()
        self.cli('approve',1,self.db,'alice',SEND)
        self.assertEqual(opened(self.pairkey,self.relay.messages[self.topic].pop())['error']['code'],5102)

    def test_default_expiry_and_both_methods(self):
        self.namespace['methods'].append(TYPED)
        self.pair()
        started = int(time.time())
        self.cli('approve', 1, self.db, 'alice', SEND + ',' + TYPED)
        with sqlite3.connect(self.store) as db:
            expiry, methods = db.execute('SELECT expiry, methods FROM sessions').fetchone()
        self.assertLessEqual(started + 86400, expiry)
        self.assertLessEqual(expiry, int(time.time()) + 86400)
        self.assertEqual(methods, SEND + ',' + TYPED)

    def test_expired(self):
        self.approve()
        with sqlite3.connect(self.store) as db:
            db.execute('UPDATE sessions SET expiry=unixepoch()')
        self.cli('listen',1,2,ok=False)
        self.cli('revoke',1,ok=False)
        self.assertIn(b'expired',self.cli('list'))
        self.assertEqual(len(self.relay.published),2)

    def test_typed_and_peer_delete(self):
        self.namespace['methods'] = [TYPED]
        self.approve(TYPED)
        request = dict(method=TYPED,params=[ETH,'{}'],expiryTimestamp=self.until)
        messages = [rpc('wc_sessionRequest',dict(chainId=CHAIN,request=request)),rpc('wc_sessionDelete',dict(code=6000),456)]
        self.relay.messages[self.session].append(seal(self.key,messages[0]))
        self.assertIn(b'recorded',self.cli('listen',1,2))
        self.relay.messages[self.session].append(seal(self.key,messages[1]))
        self.cli('listen',1,2)
        self.cli('listen',1,2,ok=False)
        self.assertIn(b'revoked',self.cli('list'))
        self.assertEqual(len(self.relay.published),2)

    def test_junk_before_proposal_and_request(self):
        self.relay.messages[self.topic].extend(['!', seal(self.pairkey, b'{')])
        self.approve()
        self.assertIn(b'Skipped: 2', self.output)
        req = dict(method=SEND, params=[{'from': ETH}], expiryTimestamp=self.until)
        valid = rpc('wc_sessionRequest', dict(chainId=CHAIN, request=req))
        self.relay.messages[self.session].extend([seal(os.urandom(32), valid), seal(self.key, b'{'),
                                                  seal(self.key, valid)])
        out = self.cli('listen', 1, 3)
        self.assertIn(b'Skipped: 2', out)
        self.assertIn(b'recorded', out)
        self.assertEqual(self.relay.receipts, [100, 101, 102, 100, 101, 102])

    def test_stored_batch_with_settlement_receipt(self):
        self.approve()
        self.relay.batch = True
        req = dict(method=SEND, params=[{'from': ETH}], expiryTimestamp=self.until)
        ack = dict(jsonrpc='2.0', id=2, result=True)
        valid = rpc('wc_sessionRequest', dict(chainId=CHAIN, request=req))
        self.relay.messages[self.session].extend(seal(self.key, msg) for msg in (ack, valid))
        out = self.cli('listen', 1, 3)
        self.assertIn(b'Skipped: 1', out)
        self.assertIn(b'recorded', out)
        self.assertEqual(self.relay.receipts, [100, 100, 101])

    def test_junk_flood(self):
        self.approve()
        self.relay.batch = True
        self.relay.messages[self.session].extend(['!'] * 48)
        start = time.monotonic()
        self.cli('listen', 1, 5, ok=False)
        self.assertLess(time.monotonic() - start, 5)
        self.assertIn(b'Skipped: 32', self.output)
        self.assertEqual(len(self.relay.published), 2)

    def test_client(self):
        peer = BINARY.parent/'connect-test'/'peer.cjs'
        path = self.root/'uri'
        proc = subprocess.Popen(['node',peer,self.relay.url,path],cwd=self.root,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        def line():
            self.assertTrue(select.select([proc.stdout],[],[],12)[0],self.relay.errors)
            return proc.stdout.readline().strip()
        try:
            self.assertEqual(line(),b'ready')
            uri = path.read_text()
            self.secrets.append(parse_qs(urlsplit(uri).query)['symKey'][0])
            self.cli('pair',uri=uri)
            self.cli('approve',1,self.db,'alice',SEND,self.until)
            self.assertEqual(json.loads(line()),dict(expiry=self.until,namespaces=dict(eip155=dict(self.namespace,accounts=[CHAIN+':'+ETH.lower()]))))
            out = self.cli('listen', 1, 3)
            self.assertIn(b'Skipped: 1', out)
            self.assertIn(b'recorded', out)
            self.cli('revoke',1)
            self.assertEqual(proc.wait(10),0)
        finally:
            if proc.poll() is None:
                proc.kill()
            stdout,stderr = proc.communicate()
            self.assertFalse(any(s.encode() in stdout+stderr for s in self.secrets))
            self.assertFalse(stderr,stderr)

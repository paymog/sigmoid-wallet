import base64
from collections import defaultdict
from hashlib import sha256
import json
import os
import re
import rlp
from pathlib import Path
import select
import sqlite3
import subprocess
import tempfile
import threading
import time
import unittest
from urllib.parse import parse_qs, urlsplit

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives import hashes
from eth_account import Account
from eth_account.messages import encode_typed_data
from eth_utils import keccak
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from cryptography.hazmat.primitives.kdf.hkdf import HKDF
from embit import base58
from websockets.exceptions import ConnectionClosed
from websockets.sync.server import serve

import anvil_check as evm
from test_typed import ballot, CONTRACT, doc, fields, vote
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
        self.drop_ack = False
        self.before_send = None
        self.server = serve(self.handle, '127.0.0.1', 0, close_timeout=1, process_request=self.handshake)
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

    def handshake(self, ws, request):
        if self.before_send:
            try:
                self.before_send()
            except Exception as exc:
                self.errors.append(exc)
                raise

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
                if self.drop_ack and method == 'irn_publish':
                    self.messages[p['topic']].append(p['message'])
                    return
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
        flags = [] if args[0] in ('list', 'requests', 'prepare') else ['--relay', relay or self.relay.url, '--project', 'privateProject']
        proc = subprocess.run([CONNECT,self.store,*flags,*map(str,args)], input=uri.encode(), capture_output=True, timeout=18)
        self.output += proc.stdout + proc.stderr
        if self.store.exists() and self.store.stat().st_size:
            with sqlite3.connect(self.store) as db:
                self.secrets.extend(x for x, in db.execute('SELECT seed FROM identity UNION SELECT secret FROM sessions WHERE secret IS NOT NULL'))
        self.assertFalse(any(s.encode() in self.output or s.encode() in self.db.read_bytes() for s in self.secrets))
        if args[0] != 'prepare' or not ok:
            self.assertEqual(self.before,self.db.read_bytes())
        self.before = self.db.read_bytes()
        self.assertEqual(proc.returncode == 0,ok,proc.stdout + proc.stderr)
        self.assertGreaterEqual(proc.returncode,0)
        if args[0] in ('answer','vote','refuse') and (ok or relay == 'ws://127.0.0.1:1'):
            with sqlite3.connect(self.store) as db:
                review, key, message = db.execute(
                    'SELECT r.review,s.secret,a.message FROM sessions s JOIN requests r ON r.session=s.id '
                    'JOIN answers a ON a.topic=s.topic AND a.id=r.id WHERE s.id=? AND r.id=?',
                    (args[1],str(args[2]))).fetchone()
            shown, reply = proc.stdout.decode().split('\nReply: ')
            self.assertEqual(shown,review)
            self.assertEqual(json.loads(reply.splitlines()[0]),opened(bytes.fromhex(key),message))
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
            return rpc('wc_sessionRequest',dict(chainId=chain, request=dict(method=method,params=[{'from':sender,'to':ETH}],expiryTimestamp=expiry)))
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
        request = dict(method=TYPED,params=[ETH,json.dumps(ballot(11155111))],expiryTimestamp=self.until)
        messages = [rpc('wc_sessionRequest',dict(chainId=CHAIN,request=request)),rpc('wc_sessionDelete',dict(code=6000),456)]
        self.relay.messages[self.session].append(seal(self.key,messages[0]))
        self.assertIn(b'recorded',self.cli('listen',1,2))
        self.cli('refuse',1,123,relay='ws://127.0.0.1:1',ok=False)
        self.relay.messages[self.session].append(seal(self.key,messages[1]))
        self.cli('listen',1,2)
        self.cli('listen',1,2,ok=False)
        self.cli('resend',1,123,ok=False)
        self.assertIn(b'revoked',self.cli('list'))
        self.assertEqual(len(self.relay.published),2)

    def deliver(self, params, method=SEND, ok=False, duplicate=False):
        req = dict(method=method, params=params, expiryTimestamp=self.until)
        msg = json.dumps(rpc('wc_sessionRequest', dict(chainId=CHAIN, request=req)))
        if duplicate:
            msg = msg.replace('"to":', f'"to":"{ETH}", "to":')
        self.relay.messages[self.session].append(seal(self.key, msg.encode()))
        return self.cli('listen', 1, 2, ok=ok)

    def test_fixed_reply_is_scoped_and_retryable(self):
        self.approve()
        tx = {'from': ETH.lower(), 'to': '0x' + CONTRACT[2:].upper()}
        self.deliver([tx], ok=True)
        first, key = self.session, self.key
        other = os.urandom(32)
        self.secrets.append(other.hex())
        self.session, self.key = sha256(other).hexdigest(), other
        with sqlite3.connect(self.store) as db:
            db.execute("INSERT INTO sessions SELECT 2,'second',?,?,doc,expiry,status,profile,chain,account,methods FROM sessions WHERE id=1",
                       (self.session, other.hex()))
        req = dict(method=SEND, params=[tx], expiryTimestamp=self.until)
        self.relay.messages[self.session].append(seal(other,rpc('wc_sessionRequest',dict(chainId=CHAIN,request=req))))
        self.cli('listen',2,2)
        self.cli('refuse',1,123,relay='ws://127.0.0.1:1',ok=False)
        with sqlite3.connect(self.store) as db:
            message, = db.execute('SELECT message FROM answers WHERE topic=?',(first,)).fetchone()
        self.cli('resend',2,123,ok=False)
        self.relay.drop_ack = True
        self.cli('resend',1,123,ok=False)
        self.assertIn(b'unknown',self.output)
        self.relay.drop_ack = False
        self.cli('refuse',1,123)
        self.cli('resend',1,123,ok=False)
        self.cli('refuse',1,123,ok=False)
        self.assertEqual(self.relay.messages[first],[message,message])
        self.assertFalse(self.relay.messages[self.session])
        self.assertEqual(opened(key,message)['error']['code'],5000)
        with self.assertRaises(InvalidTag):
            opened(other,message)
        self.relay.messages[first] = [seal(key,rpc('wc_sessionRequest',dict(chainId=CHAIN,request=req)))]
        self.cli('listen',1,2,ok=False)
        self.assertFalse(self.relay.messages[first])
        self.cli('revoke',1)
        self.cli('refuse',2,123)
        self.assertEqual(opened(other,self.relay.messages[self.session].pop())['id'],123)

    def test_end_during_dial(self):
        self.approve()
        self.deliver([{'from': ETH, 'to': evm.TO}], ok=True)
        def change(sql):
            def before_send():
                with sqlite3.connect(self.store) as db:
                    self.assertEqual(db.execute('SELECT confirmed FROM answers').fetchall(),[(0,)])
                    db.execute(sql)
            self.relay.before_send = before_send
        with sqlite3.connect(self.store) as db:
            doc, = db.execute('SELECT doc FROM requests').fetchone()
        change("UPDATE requests SET doc=json_set(doc,'$.params.request.expiryTimestamp',unixepoch())")
        self.cli('refuse',1,123,ok=False)
        with sqlite3.connect(self.store) as db:
            db.execute('UPDATE requests SET doc=?',(doc,))
        change("UPDATE sessions SET topic='replaced'")
        self.cli('resend',1,123,ok=False)
        with sqlite3.connect(self.store) as db:
            db.execute('UPDATE sessions SET topic=?',(self.session,))
        change('UPDATE sessions SET expiry=unixepoch()')
        self.cli('resend',1,123,ok=False)
        with sqlite3.connect(self.store) as db:
            db.execute('UPDATE sessions SET expiry=?',(self.until,))
        change("UPDATE sessions SET status='revoked',secret=NULL")
        self.cli('resend',1,123,ok=False)
        self.assertFalse(self.relay.messages[self.session])
        self.assertEqual(len(self.relay.published),2)

    def test_refused_calls(self):
        self.namespace['methods'].append(TYPED)
        self.approve(SEND + ',' + TYPED)
        self.relay.close_after = True
        tx = {'from': ETH, 'to': evm.TO}
        call = '0xa9059cbb' + ETH[2:].zfill(64) + f'{2**128+1:064x}'
        grant = '0x095ea7b3' + call[10:74]
        for method in ('personal_sign', 'eth_sign', 'eth_signTransaction', 'wallet_sendCalls'):
            self.deliver([tx], method)
        for bad in ('0x' + 'ab'*32, '{}', '{"types":{},"types":{}}', json.dumps(ballot(1)),
                    json.dumps(ballot(11155111, support=3)),
                    *(json.dumps(doc(k, {k:fields(amount='uint256')}, {'amount':1}, ballot(11155111)['domain']))
                      for k in ('Permit', 'Order'))):
            self.deliver([ETH,bad], TYPED)
        for change in [
            {'from':ETH.replace('Ef','ef')}, {'to':CONTRACT.replace('Cc','cc',1)},
            {'to': None}, {'to':'0x'}, {'from':evm.TO}, {'chainId':'0x1'}, {'unknown':'0x1'},
            {'accessList':[]}, {'blobVersionedHashes':[]}, {'authorizationList':[]},
            {'data':call,'value':'0x1'}, {'data':call+'00'}, {'data':call[:-2]},
            {'data':call[:10]+'01'+call[12:]}, {'data':'0x12345678'+call[10:]},
            {'data':grant+'f'*64}, {'data':'0x095ea7b3'+'0'*127+'1'},
            {'data':'0xz0'}, {'data':'0x0'}, {'data':'0x'+'ab'*4000},
            {'value':'0x00'}, {'value':'0x'}, {'value':1}, {'value':hex(2**256)},
            {'nonce':'-1'}, {'nonce':hex(2**64)}, {'gasPrice':'0xzz'}, {'gas':'1'}, {'maxFeePerGas':'0x01'},
        ]:
            with self.subTest(fields=change):
                self.deliver([tx | change])
        self.deliver([{'from':ETH}])
        self.deliver([tx,tx])
        self.deliver([tx], duplicate=True)
        with sqlite3.connect(self.store) as db:
            for table in ('seen', 'requests'):
                self.assertEqual(db.execute(f'SELECT * FROM {table}').fetchall(), [])
        out = self.deliver([tx | {'data':'0x'+call[2:].upper()}], ok=True)
        self.assertIn(str(2**128+1).encode(), out)
        self.deliver([tx | {'value':'0x1'}])
        self.assertIn(str(2**128+1).encode(), self.cli('requests'))
        self.assertEqual(len(self.relay.published), 2)

    def test_atomic_admission(self):
        self.approve()
        with sqlite3.connect(self.store) as db:
            db.execute("CREATE TRIGGER full BEFORE INSERT ON requests BEGIN SELECT raise(ABORT,'full'); END")
        tx = {'from':ETH, 'to':evm.TO, 'data':'0x095ea7b3'+ETH[2:].zfill(64)+'0'*64}
        self.deliver([tx])
        with sqlite3.connect(self.store) as db:
            db.execute('DROP TRIGGER full')
            self.assertEqual(db.execute('SELECT * FROM seen').fetchall(), [])
        self.assertIn(b'base units: 0', self.deliver([tx], ok=True))

    def test_ballot_binding(self):
        self.namespace['methods'] = [TYPED]
        self.approve(TYPED)
        text = json.dumps(ballot(11155111))
        self.deliver([ETH,text], TYPED, True)
        path = self.root/'vote'
        args = ('prepare',1,123,self.db,'--governor',CONTRACT,path)
        self.cli(*args[:-2],ETH,path,ok=False)
        with sqlite3.connect(self.store) as db:
            doc, = db.execute('SELECT doc FROM requests').fetchone()
            altered = json.loads(doc)
            altered['params']['request']['params'][1] = json.dumps(ballot(11155111, support=0))
            db.execute('UPDATE requests SET doc=?', (json.dumps(altered),))
        self.cli(*args,ok=False)
        with sqlite3.connect(self.store) as db:
            db.execute('UPDATE requests SET doc=?', (doc,))
        for field,value in [('address',evm.TO),('network','mainnet')]:
            with sqlite3.connect(self.db) as db:
                original, = db.execute(f'SELECT {field} FROM profiles').fetchone()
                db.execute(f'UPDATE profiles SET {field}=?',(value,))
            self.before = self.db.read_bytes()
            self.cli(*args,ok=False)
            with sqlite3.connect(self.db) as db:
                db.execute(f'UPDATE profiles SET {field}=?',(original,))
        self.before = self.db.read_bytes()
        self.assertFalse(path.exists())
        self.cli(*args)
        self.cli(*args,ok=False)
        self.assertEqual(path.stat().st_mode & 0o777,0o600)
        self.assertEqual(path.read_bytes(),text.encode())
        path.unlink()
        with sqlite3.connect(self.store) as db:
            db.execute("UPDATE requests SET doc=json_set(doc,'$.params.request.expiryTimestamp',0)")
        self.cli(*args,ok=False)
        with sqlite3.connect(self.store) as db:
            db.execute('UPDATE requests SET doc=?', (doc,))
        self.cli('revoke',1)
        self.cli(*args,ok=False)
        self.assertFalse(path.exists())

    def test_junk_before_proposal_and_request(self):
        self.relay.messages[self.topic].extend(['!', seal(self.pairkey, b'{')])
        self.approve()
        self.assertIn(b'Skipped: 2', self.output)
        req = dict(method=SEND, params=[{'from': ETH, 'to': ETH}], expiryTimestamp=self.until)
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
        req = dict(method=SEND, params=[{'from': ETH, 'to': ETH}], expiryTimestamp=self.until)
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

    def test_replacement_after_unknown_submission(self):
        node = evm.Anvil()
        self.addCleanup(node.doCleanups)
        node.start('eth','sepolia',11155111)
        self.db = Path(node.args[1])
        self.before = self.db.read_bytes()
        self.approve()
        self.deliver([{'from':ETH, 'to':evm.TO, 'value':'0x11'}],ok=True)
        out = self.cli('prepare',1,123,self.db,node.port,hex(evm.TIP),hex(evm.CAP),hex(21000*evm.CAP))
        plan = re.search(rb'Unsigned plan: ([a-f0-9]{64})',out)[1].decode()
        def drop(method, *params):
            value = node.rpc(method,*params)
            return None if method == 'eth_sendRawTransaction' else {'result':value}
        with evm.proxy(drop) as port:
            self.assertNotEqual(node.submit(node.sign_item(plan),port,plan).returncode,0)
        self.before = self.db.read_bytes()
        self.cli('answer',1,123,self.db,ok=False)
        self.assertIn(b'Submission unknown',self.output)
        self.assertIn(b'pending',node.ok('evm-status',plan,node.port))
        node.ok('evm-speed-up',plan,node.port,'fast',hex(2*evm.TIP),hex(2*evm.CAP),hex(42000*evm.CAP))
        signed = node.sign_item('fast')
        with evm.proxy(drop) as port:
            self.assertNotEqual(node.submit(signed,port,'fast').returncode,0)
        self.before = self.db.read_bytes()
        self.cli('answer',1,123,self.db,ok=False)
        self.assertFalse(self.relay.messages[self.session])
        node.rpc('evm_mine')
        self.assertIn(b'confirmed',node.ok('evm-status',plan,node.port))
        with sqlite3.connect(self.db) as db:
            db.execute("UPDATE connect_plans SET request='124'")
        self.before = self.db.read_bytes()
        self.cli('answer',1,123,self.db,ok=False)
        with sqlite3.connect(self.db) as db:
            db.execute("UPDATE connect_plans SET request='123'")
            txid, = db.execute("SELECT txid FROM evm_attempts WHERE plan='fast'").fetchone()
            db.execute("UPDATE evm_attempts SET txid=? WHERE plan='fast'",('0x'+'01'*32,))
        self.before = self.db.read_bytes()
        self.cli('answer',1,123,self.db,ok=False)
        with sqlite3.connect(self.db) as db:
            db.execute("UPDATE evm_attempts SET txid=? WHERE plan='fast'",(txid,))
        self.before = self.db.read_bytes()
        self.cli('answer',1,123,self.db)
        message, = self.relay.messages[self.session]
        self.assertEqual(opened(self.key,message)['result'],'0x'+keccak(bytes.fromhex(signed.decode()[2:])).hex())

    def test_client(self):
        peer = BINARY.parent/'connect-test'/'peer.cjs'
        path = self.root/'uri'
        node = evm.Anvil()
        self.addCleanup(node.doCleanups)
        node.start('eth','sepolia',11155111)
        self.db = Path(node.args[1])
        self.before = self.db.read_bytes()
        proc = subprocess.Popen(['node',peer,self.relay.url,path],cwd=self.root,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        def line():
            self.assertTrue(select.select([proc.stdout],[],[],12)[0],self.relay.errors)
            data = proc.stdout.readline().strip()
            self.assertFalse(any(s.encode() in data for s in self.secrets))
            return data
        def send(method, params):
            proc.stdin.write(json.dumps(dict(method=method,params=params)).encode()+b'\n')
            proc.stdin.flush()
            self.assertEqual(line(),b'sent')
            out = self.cli('listen',1,3)
            self.assertIn(b'Loopback',out)
            self.assertIn(b'recorded',out)
            self.assertIn(out.split(b'recorded.\n')[1].strip(),self.cli('requests'))
            return re.search(rb'Session 1, request (\d+)',out)[1].decode()

        def prepare(data, value=0):
            tx = {'from':ETH, 'to':evm.TO, 'data':data, 'chainId':hex(11155111), 'value':hex(value),
                  'gas':'0x1', 'nonce':'0xff', 'maxFeePerGas':'0x1', 'maxPriorityFeePerGas':'0x0'}
            self.before = self.db.read_bytes()
            request = send(SEND,[tx])
            args = ('prepare',1,request,self.db,node.port,hex(evm.TIP),hex(evm.CAP),hex(100000*evm.CAP))
            if value:
                with sqlite3.connect(self.store) as db:
                    original, = db.execute('SELECT doc FROM requests WHERE id=?',(request,)).fetchone()
                    db.execute("UPDATE requests SET doc=json_set(doc,'$.params.request.params[0].value','0x12') WHERE id=?",(request,))
                self.cli(*args,ok=False)
                with sqlite3.connect(self.store) as db:
                    db.execute('UPDATE requests SET doc=? WHERE id=?',(original,request))
            out = self.cli(*args)
            self.assertEqual(out,self.cli(*args))
            self.assertEqual(out.count(b'Loopback'),2)
            self.assertIn(b'not used',out)
            name = re.search(rb'Unsigned plan: ([a-f0-9]{64})',out)[1].decode()
            with sqlite3.connect(self.db) as db:
                self.assertEqual(db.execute('SELECT session,request,origin FROM connect_plans WHERE plan=?',(name,)).fetchall(),
                                 [(1,request,'"Loopback"')])
            payload = node.plan(name)['payload'].split('0x')[1]
            fields = rlp.decode(bytes.fromhex(payload[2:]))
            self.assertEqual([int.from_bytes(x) for x in fields[2:4]], [evm.TIP,evm.CAP])
            self.assertEqual(fields[5:8],[bytes.fromhex(evm.TO[2:]),value.to_bytes((value.bit_length()+7)//8),bytes.fromhex(data[2:])])
            return name, request

        try:
            self.assertEqual(line(),b'ready')
            uri = path.read_text()
            self.secrets.append(parse_qs(urlsplit(uri).query)['symKey'][0])
            self.cli('pair',uri=uri)
            self.namespace['methods'].append(TYPED)
            self.cli('approve',1,self.db,'alice',SEND+','+TYPED,self.until)
            self.assertEqual(json.loads(line()),dict(expiry=self.until,namespaces=dict(eip155=dict(self.namespace,accounts=[CHAIN+':'+ETH.lower()]))))
            name, request = prepare('0x',17)
            self.cli('answer',1,request,self.db,ok=False)
            self.assertIn(b'Skipped: 1', self.output)
            node.ok('evm-preview',name,node.port)
            self.assertEqual(node.rpc('eth_getTransactionCount',ETH,'pending'),'0x0')
            sent = node.submit(node.sign_item(name),plan=name)
            self.assertEqual(sent.returncode,0,sent.stderr)
            node.rpc('evm_mine')
            self.assertEqual(node.rpc('eth_getBalance',evm.TO,'latest'),hex(17))
            self.before = self.db.read_bytes()
            self.cli('answer',1,request,self.db)
            self.assertEqual(json.loads(line()),{'result':sent.stdout.decode().split()[0]})
            self.cli('answer',1,request,self.db,ok=False)
            self.cli('refuse',1,request,ok=False)

            amount = 2**128 + 1
            who = ('34'*20).zfill(64)
            node.rpc('anvil_setStorageAt',evm.TO,'0x'+ETH[2:].zfill(64),f'0x{amount:064x}')
            node.rpc('anvil_setCode',evm.TO,evm.token_code())
            node.rpc('evm_mine')
            node.sync()
            node.ok('evm-token','alice',node.port,'usd',evm.TO,'6')
            name, _ = prepare('0xa9059cbb'+who+f'{amount:064x}')
            sent = node.submit(node.sign_item(name),plan=name)
            self.assertEqual(sent.returncode,0,sent.stderr)
            node.rpc('evm_mine')
            node.approval_token()
            _, refused = prepare('0x095ea7b3'+who+f'{amount:064x}')
            self.cli('refuse',1,refused)
            self.assertEqual(json.loads(line()),{'error':5000})
            self.cli('answer',1,refused,self.db,ok=False)
            with sqlite3.connect(self.db) as db:
                self.assertEqual(db.execute('SELECT count(*) FROM evm_plans').fetchone(),(3,))

            text = json.dumps(ballot(11155111), indent=2)
            request = send(TYPED,[ETH,text])
            path = self.root/'ballot.json'
            self.cli('prepare',1,request,self.db,'--governor',CONTRACT,path)
            self.assertEqual(path.read_bytes(),text.encode())
            review = vote(path.read_bytes(),profile='eth:sepolia')
            self.assertEqual(review.returncode,0,review.stderr)
            sigfile = self.root/'signature'
            signature = vote(path.read_bytes(),review.stdout.strip().decode(),profile='eth:sepolia')
            self.assertEqual(signature.returncode,0,signature.stderr)
            sig = bytes.fromhex(signature.stdout.decode()[2:])
            order = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
            high = (order-int.from_bytes(sig[32:64])).to_bytes(32)
            other = Account.from_key(bytes([1])*32).sign_message(encode_typed_data(full_message=json.loads(text)))
            changed = ballot(11155111,support=0)
            code = vote(changed,profile='eth:sepolia').stdout.strip().decode()
            different = vote(changed,code,profile='eth:sepolia')
            self.assertEqual(different.returncode,0,different.stderr)
            for bad in (sig[:-1], sig+b'X', sig[:64]+b'\0', sig[:32]+high+bytes([55-sig[64]]),
                        other.signature, bytes.fromhex(different.stdout.decode()[2:]), bytes(64)+b'\x1b'):
                sigfile.write_text('0x'+bad.hex())
                self.cli('vote',1,request,sigfile,ok=False)
            sigfile.write_bytes(signature.stdout)
            self.cli('vote',1,request,sigfile,relay='ws://127.0.0.1:1',ok=False)
            self.cli('refuse',1,request,ok=False)
            self.cli('resend',1,request)
            result = json.loads(line())['result']
            self.assertEqual(result,signature.stdout.strip().decode())
            self.assertEqual(Account.recover_message(encode_typed_data(full_message=json.loads(text)),signature=result),ETH)
            self.assertEqual(sum(int(p['tag'])==1109 for p in self.relay.published),3)
            self.cli('revoke',1)
            self.assertEqual(proc.wait(10),0)
        finally:
            if proc.poll() is None:
                proc.kill()
            stdout,stderr = proc.communicate()
            self.assertFalse(any(s.encode() in stdout+stderr for s in self.secrets))
            self.assertFalse(stderr,stderr)

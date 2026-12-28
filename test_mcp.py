import asyncio
import hashlib
from http.client import HTTPConnection
from http.server import BaseHTTPRequestHandler, HTTPServer
from threading import Thread
import json
import os
import signal
import socket
import sqlite3
import subprocess
import tempfile
import unittest
from pathlib import Path

from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client
from mcp.shared.exceptions import McpError

from check import BINARY
from test_results import ODD, view
from test_wallet import wallet


SERVER = BINARY.with_name('sigmoid-mcp')
LIBS = {k: v for k, v in os.environ.items() if k.startswith('BEND_LIB')}


def agent(db, profile, port, *, cookie=None, refused=False, **args):
    """Record and forward the exact RPC requests, including errors, to a local fixture."""
    methods = []

    class Relay(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def do_POST(self):
            data = self.rfile.read(int(self.headers['Content-Length']))
            request = json.loads(data)
            methods.append(request.get('method', request.get('type')))
            conn = HTTPConnection('127.0.0.1', int(port), timeout=10)
            try:
                conn.request('POST', self.path, data, dict(self.headers))
                response = conn.getresponse()
                body = response.read()
                self.send_response(response.status)
                self.send_header('Content-Length', str(len(body)))
                self.end_headers()
                self.wfile.write(body)
            finally:
                conn.close()

    async def call():
        grant = ['--node', profile, str(relay.server_port)]
        if cookie:
            grant = ['--bitcoin-node', profile, str(relay.server_port), str(cookie)]
        config = StdioServerParameters(command=str(SERVER), env=LIBS, args=[
            str(db), '--profile', profile, *grant, '--profile', 'decoy', '--node', 'decoy', '1'])
        async with stdio_client(config) as pipes, ClientSession(*pipes) as session:
            await session.initialize()
            tool = 'simulate_plan' if 'plan' in args else 'preview_payment'
            return await session.call_tool(tool, dict(profile=profile, **args))

    before = Path(db).read_bytes()
    dirs = set(Path('/tmp').glob('sigmoid-mcp-*'))
    with HTTPServer(('127.0.0.1', 0), Relay) as relay:
        Thread(target=relay.serve_forever, args=(0.01,), daemon=True).start()
        try:
            result = asyncio.run(asyncio.wait_for(call(), 40))
        finally:
            relay.shutdown()
    assert not set(Path('/tmp').glob('sigmoid-mcp-*')) - dirs
    assert Path(db).read_bytes() == before
    assert not any('send' in m.lower() or 'submit' in m.lower() for m in methods), methods
    assert result.isError == refused, (result, methods)
    data = result.structuredContent
    assert data == json.loads(result.content[0].text)
    if refused:
        assert str(db) not in str(data)
        return data['error']
    assert methods
    body = data['result']
    assert body['saved'] is body['reserved'] is False
    for key in ('payload', 'psbt', 'raw', 'message', 'identity', 'action'):
        assert f'"{key}":' not in result.content[0].text
    return body


def compare_preview(body, args, plan, report=None):
    review = json.loads(view(*args, 'review', plan).stdout)['result']
    for field in ('identity', 'name', 'state'):
        del review[field]
    assert body['review'] == review, (body, review)
    if report is not None:
        report = {k: v for k, v in report.items() if k != 'plan'}
    assert body['simulation'] == report, body
    assert body['not_covered']


class MCP(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Path(tmp.name) / 'wallet?#%2f-λ.db'
        self.args = ['--db', str(self.db)]
        self.server = [str(self.db), '--profile', 'alice']
        self.assertEqual(wallet(*self.args, 'list').returncode, 0)
        with sqlite3.connect(self.db) as db:
            db.executescript('''
                INSERT INTO profiles VALUES('alice','btc','signet','address','path'),
                                           ('bob','btc','signet','private-address','secret');
                CREATE TABLE checkpoints(name,tip,refreshed_at);
                INSERT INTO checkpoints VALUES('alice','tip',100),('bob','hidden',101);
                CREATE TABLE ledger(name,txid,vout,sats,address,depth,status,spender);
                INSERT INTO ledger VALUES('bob','private',0,990,'hidden',1,'confirmed',NULL);
                CREATE TABLE reservations(network,txid,vout,plan);
                CREATE TABLE plans(id,name,network,state,psbt,recipients,refreshed_at);
                INSERT INTO plans VALUES('rent','alice','signet','submitted','psbt','outputs',123),
                                        ('private','bob','signet','submitted','psbt','outputs',456);
                CREATE TABLE submissions(plan,txid);
                INSERT INTO submissions VALUES('rent','hash'),('private','hidden');
                CREATE TABLE tracked(name,txid,inputs,prior,depth,pool,rival,confirmed);
                INSERT INTO tracked VALUES('alice','hash','[]',0,3,0,NULL,0);
                CREATE TABLE replacements(parent,child);
                INSERT INTO replacements VALUES('rent','private');
                CREATE TABLE batches(plan,csv,change_hex);
                INSERT INTO batches VALUES('private','sensitive-reference','');
                CREATE TABLE descriptors(name,receive,change);
                INSERT INTO descriptors VALUES('alice','wsh(sortedmulti(...))','change');
                CREATE TABLE receive_legacy(xpub,external);
                CREATE TABLE receive_addresses(xpub,network,position,address);
                INSERT INTO receive_addresses VALUES('address','signet',0,'saved'),
                                                    ('private-address','signet',0,'private');
            ''')
            db.execute("INSERT INTO ledger VALUES('alice','hash',0,15,?,4,'confirmed',NULL)", (ODD,))

    async def client(self):
        config = StdioServerParameters(command=str(SERVER), args=self.server, env=LIBS)
        async with stdio_client(config) as pipes, ClientSession(*pipes) as session:
            init = await session.initialize()
            self.assertEqual(init.protocolVersion, '2025-11-25')
            await session.send_ping()
            tools = (await session.list_tools()).tools
            offered = json.loads((SERVER.parent / 'capabilities.json').read_text())['interfaces']['agent']
            self.assertCountEqual([t.name for t in tools], offered['tools'])
            for t in tools:
                self.assertTrue(t.annotations.readOnlyHint)
                self.assertEqual(t.annotations.openWorldHint, t.name in ('preview_payment', 'simulate_plan'))
                self.assertFalse(t.inputSchema['additionalProperties'])
            for name in ('profiles', 'balance', 'history', 'addresses', 'status'):
                args = {} if name == 'profiles' else {'profile': 'alice'}
                cli = [name, 'alice']
                if name == 'profiles':
                    cli = ['list']
                if name == 'status':
                    args = {'plan': 'rent', **args}
                    cli = ['outcome', 'rent']
                expected = json.loads(view(*self.args, *cli).stdout)
                if name == 'profiles':
                    expected['result']['profiles'] = [p for p in expected['result']['profiles'] if p['name'] == 'alice']
                response = await session.call_tool(name, args)
                self.assertFalse(response.isError, response)
                self.assertEqual(response.structuredContent, expected)
                self.assertEqual(json.loads(response.content[0].text), expected)
                self.assertNotIn('private', response.model_dump_json())
                if name == 'status':
                    self.assertEqual(expected['result']['checked_at'], '123')
            unknown = await session.call_tool('balance', {'profile': 'absent'})
            self.assertTrue(unknown.isError)
            for name in ('balance', 'history', 'addresses'):
                self.assertEqual(await session.call_tool(name, {'profile': 'bob'}), unknown)
            for profile, plan in [('bob', 'private'), ('alice', 'private'), ('alice', 'unknown')]:
                self.assertEqual(await session.call_tool('status', {'profile': profile, 'plan': plan}), unknown)
            for name, args in [('send', {}), ('profiles', {'profile': 'alice'}), ('balance', {'profile': 1}),
                               ('status', {'profile': 'alice'}), ('balance', {'profile': 'alice', 'db': '/tmp/file'})]:
                with self.assertRaises(McpError) as error:
                    await session.call_tool(name, args)
                self.assertEqual(error.exception.error.code, -32602)

    def test_read_only(self):
        digest = hashlib.sha256(self.db.read_bytes()).digest()
        self.addCleanup(self.db.parent.chmod, 0o700)
        self.addCleanup(self.db.chmod, 0o600)
        self.db.chmod(0o400)
        self.db.parent.chmod(0o500)
        asyncio.run(asyncio.wait_for(self.client(), 20))
        self.assertEqual(hashlib.sha256(self.db.read_bytes()).digest(), digest)
        self.assertEqual(list(self.db.parent.iterdir()), [self.db])

    def exchange(self, *lines, extra=()):
        proc = subprocess.run([SERVER, *self.server, *extra], input=b'\n'.join(lines) + b'\n',
                              capture_output=True, timeout=10)
        self.assertEqual(proc.returncode, 0, proc)
        return [json.loads(line) for line in proc.stdout.splitlines()]

    def test_granted_but_missing(self):
        def request(profile):
            return json.dumps({'jsonrpc': '2.0', 'id': 1, 'method': 'tools/call',
                               'params': {'name': 'balance', 'arguments': {'profile': profile}}}).encode()

        denied, absent, allowed = self.exchange(request('bob'), request('missing'), request('alice'),
                                                extra=('--profile', 'missing'))
        self.assertEqual(denied, absent)
        self.assertTrue(denied['result']['isError'])
        self.assertEqual(allowed['result']['structuredContent'], json.loads(view(*self.args, 'balance', 'alice').stdout))

    def test_preview_scope(self):
        def call(**args):
            return json.dumps(dict(jsonrpc='2.0', id=1, method='tools/call',
                                   params=dict(name='preview_payment', arguments=args))).encode()

        payment = dict(kind='bitcoin', profile='alice', to='dest', amount='1', rate='2', fee_cap='500')
        extra = ('--profile', 'missing', '--node', 'bob', '1')
        denied, absent, no_node = self.exchange(call(**dict(payment, profile='bob')),
                                                call(**dict(payment, profile='missing')), call(**payment), extra=extra)
        self.assertEqual(denied, absent)
        self.assertEqual(no_node['result']['structuredContent']['error']['code'], 'unsupported')
        invalid = [dict(payment, amount=n) for n in (0, 1.2, '', '01', '-1', '1e5', '1.0', '0x1', '9' * 79)]
        invalid += [dict(payment, **{key: '1'}) for key in ('port', 'cookie', 'genesis', 'host', 'asset', 'priority')]
        invalid += [{k: v for k, v in payment.items() if k != field} for field in ('amount', 'rate', 'fee_cap', 'kind', 'to')]
        for reply in self.exchange(*(call(**args) for args in invalid)):
            self.assertEqual(reply['result']['structuredContent']['error']['code'], 'usage')
        duplicate = call(**payment).replace(b'"amount":', b'"amount":"3","amount":')
        self.assertEqual(self.exchange(duplicate)[0]['error']['code'], -32602)
        for args in (['--node', 'alice', '65536'], ['--node', 'alice', '1', '--node', 'alice', '2']):
            self.assertNotEqual(subprocess.run([SERVER, *self.server, *args], input=b'', capture_output=True).returncode, 0)

    def test_worker_cleanup(self):
        cookie = self.db.with_name('cookie')
        cookie.write_text('__cookie__:' + 'a' * 64)
        request = dict(jsonrpc='2.0', id=1, method='tools/call', params=dict(name='preview_payment',
                       arguments=dict(profile='alice', kind='bitcoin', to='dest', amount='1', rate='2', fee_cap='500')))
        line = json.dumps(request).encode() + b'\n'
        before = self.db.read_bytes()
        dirs = set(Path('/tmp').glob('sigmoid-mcp-*'))
        with socket.socket() as node:
            node.bind(('127.0.0.1', 0))
            extra = ('--bitcoin-node', 'alice', str(node.getsockname()[1]), str(cookie))
            down = self.exchange(line.strip(), extra=extra)[0]
            self.assertEqual(down['result']['structuredContent']['error']['code'], 'unavailable')
            self.assertEqual(self.db.read_bytes(), before)
            self.assertFalse(set(Path('/tmp').glob('sigmoid-mcp-*')) - dirs)
            node.listen()
            node.settimeout(5)
            for sig in (signal.SIGALRM, signal.SIGKILL):
                with subprocess.Popen([SERVER, *self.server, *extra], stdin=subprocess.PIPE,
                                      stdout=subprocess.PIPE, stderr=subprocess.PIPE) as server:
                    server.stdin.write(line)
                    server.stdin.flush()
                    conn, _ = node.accept()
                    with conn:
                        private, = set(Path('/tmp').glob('sigmoid-mcp-*')) - dirs
                        self.assertEqual(private.stat().st_mode & 0o777, 0o700)
                        self.assertTrue((private / 'wallet').exists())
                        children = subprocess.check_output(['ps', '-eo', 'pid=,ppid='], text=True).splitlines()
                        worker, = [int(pid) for pid, parent in map(str.split, children) if int(parent) == server.pid]
                        os.kill(worker, sig)
                        output, errors = server.communicate(timeout=5)
                        self.assertFalse(errors)
                        self.assertTrue(json.loads(output)['result']['isError'])
                        self.assertFalse(private.exists())
                        self.assertEqual(self.db.read_bytes(), before)

    def test_account_snapshot(self):
        with sqlite3.connect(self.db) as db:
            db.executescript('''
                INSERT INTO profiles VALUES('sol','sol','devnet','payer','path');
                CREATE TABLE sol_accounts(name,balance,hash,expiry,coverage);
                INSERT INTO sol_accounts VALUES('sol','9007199254740993','block','1','complete');
                CREATE TABLE sol_history(name,idx,slot,signature,status);
                INSERT INTO sol_history VALUES('sol',0,10,'sig','ok'),('bob',1,11,'hidden','error');
            ''')
        replies = self.exchange(*(json.dumps({'jsonrpc': '2.0', 'id': i, 'method': 'tools/call',
                                             'params': {'name': name, 'arguments': {'profile': 'sol'}}}).encode()
                                  for i, name in enumerate(('balance', 'history'))), extra=('--profile', 'sol'))
        expected = json.loads(view(*self.args, 'sol-show', 'sol').stdout)
        self.assertEqual([r['result']['structuredContent'] for r in replies], [expected, expected])
        self.assertNotIn('hidden', str(replies))

    def test_protocol(self):
        ping = b'{"jsonrpc":"2.0","method":"ping","id":0}'
        call = b'{"jsonrpc":"2.0","method":"tools/call","id":"a","params":{"name":"profiles"}}'
        duplicate = b'{"jsonrpc":"2.0","method":"tools/call","id":1,"params":{"name":"balance","arguments":{"profile":"bob","pro\\u0066ile":"alice"}}}'
        replies = self.exchange(b'{', b'[]', b'x' * 20000, duplicate,
                                b'{"jsonrpc":"2.0","method":"notifications/initialized"}',
                                b'{"jsonrpc":"2.0","method":"unknown"}',
                                ping.replace(b'ping', b'unknown'), ping, call, extra=('--profile', 'bob'))
        self.assertEqual([r['error']['code'] for r in replies[:-2]], [-32700, -32600, -32700, -32602, -32601])
        self.assertEqual(replies[3]['id'], 1)
        self.assertEqual(replies[-2], {'jsonrpc': '2.0', 'id': 0, 'result': {}})
        self.assertEqual(replies[-1]['id'], 'a')
        self.assertEqual(replies[-1]['result']['structuredContent'], json.loads(view(*self.args, 'list').stdout))
        version = b'{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"unknown","capabilities":{},"clientInfo":{"name":"local","version":"1"}}}'
        prefix = version + b'\n' + ping[:-2] + b'"'
        split_id = 'a' * (1023 - len(prefix)) + 'λ'
        init, pong = self.exchange(prefix + split_id.encode() + b'"}')
        self.assertEqual(init['result']['protocolVersion'], '2025-11-25')
        self.assertEqual(pong['id'], split_id)
        full = ping.ljust(8192)
        accepted, oversized, recovered = self.exchange(full, full + b' ', ping)
        self.assertEqual(accepted, recovered)
        self.assertEqual(accepted['result'], {})
        self.assertEqual(oversized['error']['code'], -32700)
        with sqlite3.connect(self.db) as db:
            db.execute("UPDATE profiles SET address=printf('%040000d',1) WHERE name='alice'")
        self.assertTrue(self.exchange(call, ping)[0]['result']['isError'])
        self.db.unlink()
        failed, pong = self.exchange(call, ping)
        self.assertTrue(failed['result']['isError'])
        self.assertEqual(pong['result'], {})
        self.assertFalse(self.db.exists())
        for args in ([self.db], [*self.server, '--port', '80']):
            proc = subprocess.run([SERVER, *args], capture_output=True, input=b'', timeout=5)
            self.assertNotEqual(proc.returncode, 0)
            self.assertFalse(proc.stdout)
        help_text = subprocess.check_output([SERVER, '--help'], timeout=5)
        self.assertIn(b'sigmoid-mcp DB --profile NAME', help_text)

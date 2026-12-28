from copy import deepcopy
import json
import os
from pathlib import Path
import tempfile
from unittest.mock import patch
import random
import subprocess
import unittest

from eth_account import Account
from eth_account.messages import encode_typed_data
from eth_utils import keccak

from check import command
from test_eth import ETH_MAINNET_UNSIGNED, text
from test_profiles import ETH


COW = '0xCD2a3d9F938E13CD947Ec05AbC7FE734Df8DD826'
BOB = '0xbBbBBBBbbBBBbbbBbbBbbbbBBbBbbbbBbBbbBBbB'
CONTRACT = '0xCcCCccccCCCCcCCCCCCcCcCccCcCCCcCcccccccC'
DOMAIN = dict(name='Ether Mail', version='1', chainId=1, verifyingContract=CONTRACT)
DOMAIN_TYPES = dict(name='string', version='string', chainId='uint256', verifyingContract='address', salt='bytes32')
MAX = str(2**256 - 1)


def fields(**types):
    return [dict(name=k, type=v) for k, v in types.items()]


def doc(name, types, message, domain=DOMAIN):
    ds = fields(**{k: v for k, v in DOMAIN_TYPES.items() if k in domain})
    return dict(types=dict(EIP712Domain=ds, **types), primaryType=name, domain=domain, message=message)


def single(t, value):
    return doc('Box', {'Box': fields(x=t)}, dict(x=value))


def wire(value):
    return json.dumps(value, separators=(',', ':')).encode()


def ballot(chain=1, *, v5=True, support=1):
    types = dict(proposalId='uint256', support='uint8')
    message = dict(proposalId=MAX, support=support)
    if v5:
        types.update(voter='address', nonce='uint256')
        message.update(voter=ETH, nonce=0)
    return doc('Ballot', {'Ballot': fields(**types)}, message, dict(DOMAIN, chainId=chain))


def vote(value, code=None, profile='eth:mainnet', contract=CONTRACT, path=None):
    args = ['vote', 'review' if code is None else 'sign', '--network', profile, '--governor', contract]
    if path:
        args.extend(['--path', path])
    if code is not None:
        args.extend(['--approve', code])
    return command(args, value if isinstance(value, bytes) else wire(value))


class Votes(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name)
        env = patch.dict(os.environ, SIGMOID_HOME=str(self.home / 'state'))
        env.start()
        self.addCleanup(env.stop)

    def review(self, value, **options):
        result = vote(value, **options)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertRegex(result.stdout, rb'^[a-f0-9]{64}\n$')
        return result.stdout.strip().decode(), result.stderr.decode()

    def refused(self, result):
        self.assertEqual((result.returncode, result.stdout), (1, b''), result.stderr)

    def test_vote_signatures(self):
        self.assertIn(b'sigmoid vote', subprocess.check_output(['./sigmoid', '--help']))
        self.assertIn(b'--governor', subprocess.check_output(['./sigmoid', 'vote', '--help']))
        for profile, chain, name in [('eth:mainnet', 1, 'Ethereum Mainnet'), ('eth:sepolia', 11155111, 'Ethereum Sepolia'),
                                     ('base:mainnet', 8453, 'Base Mainnet'), ('base:sepolia', 84532, 'Base Sepolia'),
                                     ('hype:mainnet', 999, 'HyperEVM Mainnet'), ('hype:testnet', 998, 'HyperEVM Testnet')]:
            for v5 in (False, True):
                with self.subTest(profile=profile, v5=v5):
                    support = chain % 3
                    value = ballot(chain, v5=v5, support=support)
                    if v5:
                        value['message']['nonce'] = MAX
                    code, lines = self.review(value, profile=profile)
                    choice = ['against', 'for', 'abstain'][support]
                    for line in ['Action: Governor vote (Ballot)', f'Network: {name} chain ID: {chain}',
                                 'Governor: ' + CONTRACT.lower(), 'App: "Ether Mail"', 'Version: "1"',
                                 'Proposal ID: ' + MAX, f'Choice: {choice} ({support})', 'Voter: ' + ETH.lower(),
                                 'Nonce: ' + MAX if v5 else 'one vote per account', 'does not know what this proposal does',
                                 'Anyone with this signature can submit your vote', 'Review: vote:' + profile]:
                        self.assertIn(line, lines)
                    self.refused(vote(value, '0' * 64, profile))
                    # Equivalent JSON is the same vote, including address case and decimal spelling.
                    data = json.dumps(value, indent=2).replace(CONTRACT, CONTRACT.lower()).encode()
                    result = vote(data, code, profile)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertRegex(result.stdout, rb'^0x[0-9a-f]{128}1[bc]\n$')
                    sig = bytes.fromhex(result.stdout.decode()[2:])
                    self.assertLessEqual(int.from_bytes(sig[32:64]), 0x7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a0)
                    self.assertEqual(Account.recover_message(encode_typed_data(full_message=value), signature=sig), ETH)

    def test_substitution(self):
        value = ballot()
        code, _ = self.review(value)
        for section, changes in [('domain', dict(name='Other', version='2', chainId=8453, verifyingContract=BOB)),
                                 ('message', dict(proposalId='0', support=0, voter=BOB, nonce=1))]:
            for k, v in changes.items():
                with self.subTest(field=k):
                    other = deepcopy(value)
                    other[section][k] = v
                    self.refused(vote(other, code))
        self.refused(vote(value, code, contract=BOB))
        self.refused(vote(value, code, profile='base:mainnet'))
        self.refused(vote(ballot(8453), code, profile='base:mainnet'))
        self.refused(vote(value, code, path="m/44'/60'/0'/0/1"))
        moved = deepcopy(value)
        moved['domain']['verifyingContract'] = BOB
        self.refused(vote(moved, code, contract=BOB))
        self.refused(vote(ballot(v5=False), code))
        payment = text(ETH_MAINNET_UNSIGNED)
        args = ['--network', 'mainnet']
        paid = command(['eth', 'review', *args], payment)
        self.assertEqual(paid.returncode, 0, paid.stderr)
        self.refused(vote(value, paid.stdout.strip().decode()))
        self.refused(command(['eth', 'sign', *args, '--approve', code], payment))

    def test_invalid_ballots(self):
        code, _ = self.review(ballot())
        other = ballot()
        other['types']['Ballot'][1]['type'] = 'uint256'
        swapped = ballot()
        swapped['types']['Ballot'].reverse()
        extra = ballot()
        extra['types']['Unused'] = []
        domain = ballot()
        domain['types']['EIP712Domain'].append(dict(name='salt', type='bytes32'))
        domain['domain']['salt'] = '0x' + '00' * 32
        for value in [other, swapped, extra, domain, ballot(support=3), ballot(str(2**248 + 1)),
                      b'0x' + b'00' * 32, b'personal_sign', b'hello']:
            self.refused(vote(value))
            self.refused(vote(value, code))
        for field in ('name', 'version'):
            for bad in ['x\nChoice: for', 'x\r', '\x1b[31m', '\x00', '\x7f', '\u202e', 'x' * 65]:
                value = ballot()
                value['domain'][field] = bad
                self.refused(vote(value))
                self.refused(vote(value, code))
        for pin in ['0x12', CONTRACT.swapcase(), '0xc' + CONTRACT[3:]]:
            self.refused(vote(ballot(), contract=pin))

    def test_enrolled_policy_refuses_vote(self):
        from test_policy import RULES, SIGNER
        code, _ = self.review(ballot())
        rules = self.home / 'rules'
        rules.write_text(RULES.replace(SIGNER, ETH).replace('btc:signet', 'evm:1').replace('asset evm:1', 'asset evm:1:native'))
        enrolled = command(['policy', 'enroll', str(rules)])
        self.assertEqual(enrolled.returncode, 0, enrolled.stderr)
        for result in (vote(ballot()), vote(ballot(), code)):
            self.refused(result)
            self.assertIn(b'no payment facts', result.stderr)


class Typed(unittest.TestCase):
    def compare(self, value, raw=None, *, signable=None):
        if signable is None:
            signable = encode_typed_data(full_message=value)
        expected = b'\x19\x01' + signable.header + signable.body
        data = raw or wire(value)
        for args, output in [(['./typed-check'], expected.hex()), (['./sigmoid', 'typed'], '0x' + keccak(expected).hex())]:
            p = subprocess.run(args, input=data, capture_output=True, timeout=10)
            self.assertEqual((p.returncode, p.stdout, p.stderr), (0, (output + '\n').encode(), b''), data[:1000])
        return keccak(expected).hex()

    def refuse(self, value):
        data = value if isinstance(value, bytes) else wire(value)
        p = subprocess.run(['./sigmoid', 'typed'], input=data, capture_output=True, timeout=10)
        self.assertEqual((p.returncode, p.stdout), (1, b''), data[:1000])

    def test_digest_only(self):
        help_text = subprocess.check_output(['./sigmoid', '--help'])
        self.assertIn(b'sigmoid typed', help_text)
        for extra in [['sign'], ['--approve', 'yes']]:
            p = subprocess.run(['./sigmoid', 'typed', *extra], input=wire(single('bool', True)), capture_output=True)
            self.assertEqual((p.returncode, p.stdout), (2, b''))

    def test_mail(self):
        # https://eips.ethereum.org/EIPS/eip-712
        types = {'Person': fields(name='string', wallet='address'),
                 'Mail': fields(**{'from': 'Person', 'to': 'Person', 'contents': 'string'})}
        message = {'from': dict(name='Cow', wallet=COW), 'to': dict(name='Bob', wallet=BOB), 'contents': 'Hello, Bob!'}
        self.assertEqual(self.compare(doc('Mail', types, message)),
                         'be609aee343fb3c4b28e1df9e632fca64fcfaede20f02e86244efddf30957bd2')
        # https://docs.metamask.com/metamask-connect/evm/guides/sign-data/
        types = {'Mail': fields(**{'from': 'Person', 'to': 'Person[]', 'contents': 'string'}),
                 'Person': fields(name='string', wallets='address[]')}
        wallets = [BOB, '0xB0BdaBea57B0BDABeA57b0bdABEA57b0BDabEa57', '0xB0B0b0b0b0b0B000000000000000000000000000']
        message = {'contents': 'Hello, Bob!', 'to': [dict(name='Bob', wallets=wallets)],
                   'from': dict(name='Cow', wallets=[COW, '0xDeaDbeefdEAdbeefdEadbEEFdeadbeEFdEaDbeeF'])}
        # Neither the extra amount nor the unused Group is signed by MetaMask.
        extra = dict(types, Group=fields(name='string', members='Person[]'))
        self.refuse(doc('Mail', extra, dict(message, attachedMoneyInEth=4.2)))
        self.refuse(doc('Mail', types, dict(message, attachedMoneyInEth=4.2)))
        self.compare(doc('Mail', types, message))
        self.compare(doc('Mail', dict(reversed(types.items())), dict(reversed(message.items()))))
        self.compare(single('uint256[2][]', [[1, 2], [3, 4]]))
        self.compare(single('string[][2]', [[], ['café', '猫', '\U0001d11e']]))
        unicode_doc = single('string', '𝄞 (a,b) 你好')
        self.compare(unicode_doc, json.dumps(unicode_doc, ensure_ascii=False).encode())
        self.compare(doc('Note', {'Note': fields(data='bytes')}, dict(data='0xFa'), dict(name='App', salt='0x'+'ab'*32)))

    def test_shared_dependencies(self):
        types = {'Root': fields(direct='Item', indirect='Holder', empty='Item[]'),
                 'Holder': fields(item='Item'), 'Item': fields(n='int8')}
        self.compare(doc('Root', types, dict(direct=dict(n=-1), indirect=dict(item=dict(n=2)), empty=[])))

        nested = doc('Root', {'Root': fields(other='EIP712Domain')}, dict(other=dict(DOMAIN, chainId=2)))
        # full_message removes EIP712Domain before encoding the message.
        self.compare(nested, signable=encode_typed_data(nested['domain'], nested['types'], nested['message']))

    def test_protocols(self):
        def check(value):
            self.compare(value)
            refused = vote(value)
            self.assertEqual((refused.returncode, refused.stdout), (1, b''))
            self.assertIn(b'Only Governor', refused.stderr)

        check(doc('Permit', {'Permit': fields(owner='address', spender='address', value='uint256', nonce='uint256', deadline='uint256')},
                         dict(owner=COW, spender=BOB, value=MAX, nonce=0, deadline=123)))
        types = {'PermitBatch': fields(details='PermitDetails[]', spender='address', sigDeadline='uint256'),
                 'PermitDetails': fields(token='address', amount='uint160', expiration='uint48', nonce='uint48')}
        details = [dict(token=t, amount=str(2**160 - 1), expiration=123, nonce=i) for i, t in enumerate([COW, CONTRACT])]
        check(doc('PermitBatch', types, dict(details=details, spender=BOB, sigDeadline=123),
                         dict(name='Permit2', chainId=1, verifyingContract=CONTRACT)))
        types = {'SafeTx': fields(to='address', value='uint256', data='bytes', operation='uint8', safeTxGas='uint256',
                                  baseGas='uint256', gasPrice='uint256', gasToken='address', refundReceiver='address', nonce='uint256')}
        check(doc('SafeTx', types, dict(to=BOB, value=1, data='0xdeadbeef', operation=0, safeTxGas=10000,
                                              baseGas=21000, gasPrice=10, gasToken=COW, refundReceiver=COW, nonce=1),
                         dict(chainId=1, verifyingContract=CONTRACT)))
        item = dict(itemType='uint8', token='address', identifierOrCriteria='uint256', startAmount='uint256', endAmount='uint256')
        order = fields(offerer='address', zone='address', offer='OfferItem[]', consideration='ConsiderationItem[]', orderType='uint8',
                       startTime='uint256', endTime='uint256', zoneHash='bytes32', salt='uint256', conduitKey='bytes32', counter='uint256')
        types = {'OfferItem': fields(**item), 'OrderComponents': order, 'ConsiderationItem': fields(**item, recipient='address')}
        nft = dict(itemType=2, token=CONTRACT, identifierOrCriteria=1234, startAmount=1, endAmount=1)
        zero = '0x' + '00' * 32
        check(doc('OrderComponents', types, dict(offerer=COW, zone=BOB, offer=[nft], consideration=[dict(nft, recipient=COW)],
                         orderType=0, startTime=1, endTime=100, zoneHash=zero, salt=12, conduitKey=zero, counter=0)))

    def test_generated(self):
        r = random.Random(712)
        for i in range(240):
            width = 8 * (1 + i % 32)
            n = 1 + i % 32
            choices = [('bool', bool(i % 2)), ('address', '0x' + r.randbytes(20).hex()), ('string', f'\0\\"δ{i}'),
                       ('bytes', '0x' + r.randbytes(r.randrange(20)).hex()), (f'bytes{n}', '0x' + r.randbytes(n).hex()),
                       (f'uint{width}', str(r.getrandbits(width))), (f'int{width}', str(r.getrandbits(width) - 2**(width-1)))]
            r.shuffle(choices)
            names = ['a', 'b', 'c', 'd']
            sub = fields(**{k: t for k, (t, _) in zip(names, choices)})
            val = {k: v for k, (_, v) in zip(names, choices)}
            ty, data = r.choice([('Sub', val), ('Sub[]', [val] * r.randrange(4)), ('Sub[2]', [val, val]), ('Sub[][2]', [[], [val]])])
            types = {'Root': fields(x=ty, y=choices[-1][0]), 'Sub': sub}
            self.compare(doc('Root', types, dict(y=choices[-1][1], x=data), dict(chainId=i+1)))

    def test_numbers(self):
        for t, v in [('uint256', MAX), ('int256', str(-2**255)), ('int256', str(2**255-1)), ('int8', '-128'), ('int8', '127'),
                     ('uint8', 255), ('uint64', 2**53-1), ('int64', 1-2**53), ('bytes', '0x')]:
            self.compare(single(t, v))
        for t, v in [('uint256', str(2**256)), ('uint8', -1), ('uint8', 256), ('int8', -129), ('int8', 128),
                     ('int256', str(2**255)), ('int256', str(-2**255-1)), ('uint64', 2**53), ('int64', -2**53),
                     ('bool', 1), ('bool', 'true'), ('string', 5), ('bytes', '0x0'), ('bytes', '12'), ('bytes', '0xgg'),
                     ('bytes2', '0xab'), ('bytes1', '0xabcd'), ('address', BOB[:-1]), ('address', '0x' + 'FF'*20),
                     ('address', COW.replace('CD', 'cd', 1)), ('address', COW[2:]), ('uint8[2]', [1]), ('bool[]', True)]:
            self.refuse(single(t, v))
        for v in ['', '+1', '01', '-0', '-01', '0x10', '1e2', '1.0', ' 1', True, None, 1.0]:
            self.refuse(single('int256', v))
        for v in [b'1e2', b'-0', b'01', b'1.2']:
            self.refuse(wire(single('int256', 123)).replace(b'123', v))

    def test_schema(self):
        self.compare(doc('Box', {'Box': fields(item='uint8Pair'), 'uint8Pair': fields(a='uint8', b='uint8')},
                         dict(item=dict(a=1, b=2))))
        for t in ['uint', 'int', 'byte', 'bytes0', 'bytes33', 'bytes01', 'uint0', 'uint7', 'uint264', 'uint08',
                  'function', 'function()', 'fixed', 'Missing', 'Box', 'Box[]', 'uint8[0]', 'uint8[01]', 'uint8[257]', 'bool[', 'uint8]']:
            self.refuse(single(t, [] if '[' in t else '0'))
        self.refuse(single('uint', 1))
        self.refuse(single('int', 1))
        self.refuse(single('byte', '0xaa'))
        self.refuse(single('uint8[1]', [1, 2]))
        self.refuse(single('Missing[]', []))
        self.refuse(single('address', '0x' + '01'*21))
        self.refuse(single('bytes', '0Xff'))
        self.refuse(single('bytes32', 1))
        for name in ['bool', 'uint8', 'address', 'bytes32', 'uint', '1bad', 'a b', 'a,b', 'x()', 'x[]', '', 'δ']:
            self.refuse(doc(name, {name: fields(x='bool')}, dict(x=True)))
        for k in ['1a', 'a,b', '', 'x()', 'a b']:
            self.refuse(doc('Box', {'Box': fields(**{k: 'bool'})}, {k: True}))
        self.refuse(doc('Box', {'Box': fields(a='Mid[]'), 'Mid': fields(b='Box')}, dict(a=[])))
        self.refuse(doc('Box', {'Box': fields(x='bool'), 'Other': []}, dict(x=True)))
        bad = single('uint8', 1)
        bad['types']['Box'] *= 2
        self.refuse(bad)
        bad = single('uint8', 1)
        bad['types']['Box'][0]['label'] = 'Amount'
        self.refuse(bad)
        bad = single('uint8', 1)
        del bad['types']['EIP712Domain']
        self.refuse(bad)
        for key in ['EIP712Domain', 'Missing']:
            self.refuse(dict(single('uint8', 1), primaryType=key))
        for key in ['types', 'domain', 'message', 'primaryType']:
            v = single('uint8', 1)
            del v[key]
            self.refuse(v)
        for key in ['message', 'domain']:
            self.refuse(dict(single('uint8', 1), **{key: {}}))
            v = single('uint8', 1)
            v[key] = dict(v[key], extra=1)
            self.refuse(v)
        self.refuse(dict(single('uint8', 1), extra=True))
        for ds, domain in [([], {}), (fields(chainId='uint8'), dict(chainId=1)), (fields(foo='string'), dict(foo='abc')),
                           (fields(version='string', name='string'), dict(name='A', version='1'))]:
            v = single('uint8', 1)
            v['types']['EIP712Domain'], v['domain'] = ds, domain
            self.refuse(v)

    def test_framing(self):
        good = wire(single('string', 'text'))
        for data in [b'', good[:-1], good + b'{}', good + b'\0', good + b'x', b'\v' + good, good + b'\f']:
            self.refuse(data)
        for data in [b'\\ud800', b'\\udc00', b'\xed\xa0\x80', b'\xff', b'\xc0\x80']:
            self.refuse(good.replace(b'text', data))
        for key in [b'types', b'Box', b'name', b'chainId', b'x']:
            token = b'"' + key + b'":'
            self.refuse(good.replace(token, token + b'1,' + token, 1))
        nested = doc('Root', {'Root': fields(xs='Box[]'), 'Box': fields(x='uint8')}, dict(xs=[dict(x=1)]))
        self.refuse(wire(nested).replace(b'"x":1', b'"x":1,"x":1'))
        self.refuse(wire(nested).replace(b'"x":1', b'"x":1,"y":2'))
        self.refuse(wire(nested).replace(b'"x":1', b''))
        self.refuse(good.replace(b'"x":', b'"\\u0078":"text","x":'))
        self.compare(single('string', 'text'), good.ljust(65536))
        self.refuse(good.ljust(65537))
        self.refuse(good.ljust(65536) + b'{}')
        self.refuse(good.ljust(32000) + b'{}')

    def test_limits(self):
        for n in [64, 65]:
            fs = {f'x{i}': 'bool' for i in range(n)}
            test = self.compare if n == 64 else self.refuse
            test(doc('Box', {'Box': fields(**fs)}, dict.fromkeys(fs, False)))
            test(doc('A'*n, {'A'*n: fields(x='bool')}, dict(x=True)))
        for n in [31, 32]:
            types = {f'T{i}': fields(a='uint8') for i in range(n-1)}
            types['Root'] = fields(**{k: k+'[]' for k in types})
            (self.compare if n == 31 else self.refuse)(doc('Root', types, {k: [] for k in types if k != 'Root'}))
        self.compare(single('uint8[]', list(range(256))))
        self.refuse(single('uint8[]', [1]*257))
        self.compare(single('uint8[256]', list(range(256))))
        self.compare(single('uint8'+'[]'*7, []))
        self.refuse(single('uint8'+'[]'*8, []))
        value = 1
        for i in range(8):
            value = [value]
        self.refuse(single('uint8'+'[]'*8, value))
        self.compare(single('uint8'+'[]'*7, value[0]))
        for n in (8, 9):
            types = {f'Node{i}': fields(x=f'Node{i+1}') for i in range(n-1)}
            types[f'Node{n-1}'] = fields(x='uint8')
            value = 1
            for _ in range(n):
                value = dict(x=value)
            (self.compare if n == 8 else self.refuse)(doc('Node0', types, value))

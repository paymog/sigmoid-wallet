"""Prepare disposable plans or sign the files exported by the rendered tests."""
import base64
import json
import os
from pathlib import Path
import sqlite3
import sys

from check import command, invoke
from test_btc import ROOT, bip32, multisig_plan, networks, psbt, script, tx, add_checksum
from test_eth import FIELDS, envelope
from test_hype import ACTION
from test_profiles import ETH, PATH
from test_results import view
from test_sol import PAYER, BLOCKHASH, MESSAGE
from test_wallet import wallet

home = Path(sys.argv[1])
os.environ['SIGMOID_HOME'] = str(home / 'offline')
db = home / ('public.db' if len(sys.argv) == 2 else 'wallet.db')
device_root = bip32.HDKey.from_seed(b'\x02' * 32)


def prepare():
    _, _, dest, record, build = multisig_plan(home, [ROOT, device_root, device_root], (0, 0, 1))
    multi = build('380', record).stdout.decode().strip()
    net = networks.NETWORKS['regtest']
    xpub = ROOT.derive('m/84h/1h/0h').to_public().to_base58(net['xpub'])
    origin = f"[{ROOT.my_fingerprint.hex()}/84'/1'/0']{xpub}"
    mine = script.p2wpkh(ROOT.derive('m/84h/1h/0h/0/0').get_public_key())
    parent = tx.Transaction(vin=[tx.TransactionInput(b'\x04' * 32, 0)], vout=[tx.TransactionOutput(100000, mine)])
    with sqlite3.connect(db) as conn:
        conn.execute("INSERT INTO profiles VALUES('bitcoin','btc','regtest',?,?)", (mine.address(net), "m/84'/1'/0'/0/0"))
        conn.execute("INSERT INTO descriptors VALUES('bitcoin',?,?)", [add_checksum(f'wpkh({origin}/{branch}/*)') for branch in (0, 1)])
    built = wallet('build', db, 'bitcoin', 'regtest', '2', '500', dest.address(net), '0.0005', '--inputs',
                   f"{parent.txid().hex()}:0:{parent.serialize().hex()}:{ROOT.my_fingerprint.hex()}:m/84'/1'/0':{xpub}:0:0")
    assert not built.returncode, built.stderr
    with sqlite3.connect(db) as conn:
        conn.execute('CREATE TABLE plans(id TEXT PRIMARY KEY,name TEXT,network TEXT,psbt TEXT,cap TEXT,state TEXT,recipients TEXT)')
        for name, payload in [('bitcoin', built.stdout.decode().strip()), ('multi', multi)]:
            first = psbt.PSBT.from_base64(payload).tx.vout[0].serialize().hex()
            conn.execute("INSERT INTO plans VALUES(?,?,'regtest',?,'500','prepared',?)", (name, name, payload, first))
        conn.execute("INSERT INTO profiles VALUES('sol','sol','devnet',?,?)", (PAYER.decode(), "m/44'/501'/0'/0'"))
        conn.execute('CREATE TABLE sol_plans(id TEXT PRIMARY KEY,name TEXT,network TEXT,payer TEXT,hash TEXT,message TEXT)')
        conn.execute("INSERT INTO sol_plans VALUES('sol','sol','devnet',?,?,?)", (PAYER.decode(), BLOCKHASH, base64.b64encode(MESSAGE).decode()))
        conn.execute("INSERT INTO profiles VALUES('eth','eth','sepolia',?,?)", (ETH, PATH))
        conn.execute('CREATE TABLE evm_plans(id TEXT PRIMARY KEY,name TEXT,sender TEXT,raw TEXT,state TEXT)')
        conn.execute("INSERT INTO evm_plans VALUES('eth','eth',?,?,'prepared')", (ETH.lower(), '0x' + envelope(FIELDS).hex()))
        conn.execute("INSERT INTO profiles VALUES('core','hype','testnet',?,?)", (ETH, PATH))
        conn.execute('CREATE TABLE hyper_plans(id TEXT PRIMARY KEY,network TEXT,sender TEXT,action TEXT,state TEXT)')
        action = {k: ACTION[k] for k in ('type', 'hyperliquidChain', 'signatureChainId', 'token', 'destination', 'amount', 'time')}
        conn.execute("INSERT INTO hyper_plans VALUES('core','testnet',?,?,'prepared')", (ETH.lower(), json.dumps(action, separators=(',', ':'))))


def sign(name):
    plan = json.loads(view('--db', db, 'plan', name).stdout)['result']
    payload = (home / name).read_bytes()
    assert payload == (plan['payload'] + '\n').encode()
    review, sign = (plan['signer'][step][1:] for step in ('review', 'sign'))
    if name == 'multi':
        with sqlite3.connect(db) as conn:
            descriptor = conn.execute("SELECT receive FROM descriptors WHERE name='multi'").fetchone()[0]
        (home / 'descriptor').write_text(descriptor + '\n')
        for args in (review, sign):
            args[args.index('FILE')] = str(home / 'descriptor')
    checked = command(review, payload)
    assert not checked.returncode, checked.stderr
    signed = command([*sign[:-1], checked.stdout.strip().decode()], payload)
    assert not signed.returncode, signed.stderr
    (home / (name + '.signed')).write_bytes(signed.stdout)
    if name in ('multi', 'bitcoin'):
        device = psbt.PSBT.from_base64(payload.decode().strip())
        if name == 'multi':
            assert device.sign_with(device_root) == 2
            del device.inputs[0].partial_sigs[device_root.derive('m/48h/1h/1h/2h/0/4').get_public_key()]
        else:
            assert device.sign_with(ROOT) == 1
        (home / 'device.psbt').write_bytes(device.serialize())
        key, sig = next(iter(device.inputs[0].partial_sigs.items()))
        device.inputs[0].partial_sigs[key] = sig[:-2] + bytes([sig[-2] ^ 1]) + sig[-1:]
        (home / 'tampered.psbt').write_bytes(device.serialize())
    if name == 'eth':
        for target, data, path, network in [('another-plan', envelope((FIELDS[0], b'\x01', *FIELDS[2:])), PATH, 'sepolia'),
                                             ('another-key', envelope(FIELDS), PATH[:-1] + '1', 'sepolia'),
                                             ('another-network', envelope((b'\x01', *FIELDS[1:])), PATH, 'mainnet')]:
            other = invoke(['eth', 'sign', '--network', network, '--path', path], ('0x' + data.hex()).encode())
            assert not other.returncode, other.stderr
            (home / target).write_bytes(other.stdout)


if len(sys.argv) == 2:
    prepare()
else:
    sign(sys.argv[2])

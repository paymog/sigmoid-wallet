import sqlite3
import sys

from embit import networks, psbt, script
from test_btc import ROOT, fixture, command
from test_wallet import wallet


def check(db):
    request, _ = fixture(1)
    address = request.tx.vout[0].script_pubkey.address(networks.NETWORKS['regtest'])
    records = []
    for purpose, item in zip((84, 86), request.inputs):
        parent = item.non_witness_utxo
        path = f"m/{purpose}'/1'/0'"
        key = ROOT.derive(path).to_public().to_base58(networks.NETWORKS['regtest']['xpub'])
        records.append(f'{parent.txid().hex()}:0:{parent.serialize().hex()}:{ROOT.my_fingerprint.hex()}:{path}:{key}:0:0')

    def build(outputs, funds):
        return wallet('build', db, 'wpkh', 'regtest', '1', '1000', *outputs, '--inputs', *funds)

    def change_index():
        with sqlite3.connect(db) as conn:
            return conn.execute("SELECT internal FROM cursors WHERE instr((SELECT change FROM descriptors WHERE name='wpkh'),xpub)>0").fetchone()[0]

    index = change_index()
    for bad in ['00' * 32 + records[0][64:], records[0][:-1] + '1', records[0].replace(':0:', ':9:', 1)]:
        result = build([address, '0.0009'], [bad])
        assert result.returncode != 0 and not result.stdout, result
    exact = build([address, '0.00099890'], records[:1])
    assert exact.returncode == 0, exact.stderr
    assert len(psbt.PSBT.from_base64(exact.stdout.decode().strip()).outputs) == 1
    assert change_index() == index
    result = build([address, '0.001', address, '0.0011'], records)
    assert result.returncode == 0, result.stderr
    payment = psbt.PSBT.from_base64(result.stdout.decode().strip())
    expected = script.p2wpkh(ROOT.derive(f'm/84h/1h/0h/1/{index}').get_public_key())
    assert [out.value for out in payment.tx.vout] == [100000, 110000, 89770]
    assert [out.script_pubkey for out in payment.tx.vout] == [request.tx.vout[0].script_pubkey] * 2 + [expected]
    assert change_index() == index + 1
    assert all(item.non_witness_utxo.txid() == vin.txid for item, vin in zip(payment.inputs, payment.tx.vin))
    assert payment.inputs[0].taproot_bip32_derivations and payment.inputs[1].bip32_derivations
    assert payment.outputs[2].bip32_derivations
    review = command(['btc', 'review', '--network', 'regtest'], result.stdout)
    assert review.returncode == 0 and b'230 sat' in review.stderr, review


if __name__ == '__main__':
    check(sys.argv[1])

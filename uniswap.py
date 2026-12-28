"""Disposable Uniswap v3 pool. Use the checked npm artifacts from the EVM job."""
import json
import os
from pathlib import Path

from eth_abi import encode
from eth_utils import keccak

FACTORY = '0x1f98431c8ad98523631ae4a59f267346ea31f984'
ROUTER = '0xe592427a0aece92de3edee1f18e0157c05861564'
QUOTER = '0x61ffe014ba17989e743c5f6cb21bf9697530b21e'
A = '0x' + '11' * 20
B = '0x' + '22' * 20
FEE = 3000


def call(signature, types, *args):
    return '0x' + (keccak(text=signature)[:4] + encode(types, args)).hex()


def token(decimals):
    # Balances use address slots, allowances use keccak(owner || spender).
    yes = '600160005260206000f3'
    guard = '1561000057'  # jump to invalid offset zero on failed comparison
    # Stack: amount, key. Reject an underflow before storing the difference.
    debit = '805482811015' + guard + '829003905550'
    transfer = '60243533' + debit + '602435600435540160043555'
    spend = '600435600052336020526044356040600020' + debit
    move = '604435600435' + debit + '604435602435540160243555'
    topic = '7f' + keccak(text='Transfer(address,address,uint256)').hex()
    log = topic + '60206000a3'
    transfer += '60243560005260043533' + log
    move += '604435600052602435600435' + log
    methods = {
        'decimals()': f'60{decimals:02x}60005260206000f3',
        'balanceOf(address)': '6004355460005260206000f3',
        'allowance(address,address)': '6040600460003760406000205460005260206000f3',
        'approve(address,uint256)': '60243533600052600435602052604060002055' + yes,
        'transfer(address,uint256)': transfer + yes,
        'transferFrom(address,address,uint256)': spend + move + yes,
    }
    return dispatch_code(methods)


def dispatch_code(methods):
    dispatch = '60003560e01c'
    body = '60006000fd'
    for signature, code in methods.items():
        offset = 6 + 11 * len(methods) + len(body) // 2
        dispatch += '8063' + keccak(text=signature)[:4].hex() + f'1461{offset:04x}57'
        body += '5b50' + code
    return '0x' + dispatch + body


class Pool:
    def __init__(self, rpc, account):
        self.rpc = rpc
        self.account = account
        rpc('anvil_impersonateAccount', account)
        rpc('evm_setAutomine', True)
        for address, decimals in [(A, 6), (B, 18)]:
            rpc('anvil_setCode', address, token(decimals))
            rpc('anvil_setStorageAt', address, hex(int(account, 16)), '0x' + f'{10**26:064x}')
        original = self.deploy('UniswapV3Factory', FACTORY)
        # UniswapV3PoolDeployer occupies slots 0..2. Copy owner and the enabled fee tier.
        for slot in [3, int.from_bytes(keccak(encode(['uint24', 'uint256'], [FEE, 4])), 'big')]:
            value = rpc('eth_getStorageAt', original, hex(slot), 'latest')
            rpc('anvil_setStorageAt', FACTORY, hex(slot), value)
        self.deploy('SwapRouter', ROUTER, [FACTORY, '0x' + '33' * 20])
        self.deploy('QuoterV2', QUOTER, [FACTORY, '0x' + '33' * 20])
        manager = self.deploy('NonfungiblePositionManager', None, [FACTORY, '0x' + '33' * 20, '0x' + '00' * 20])
        self.send(FACTORY, call('createPool(address,address,uint24)', ['address', 'address', 'uint24'], A, B, FEE))
        self.address = '0x' + self.read(FACTORY, self.lookup(A, B))[-40:]
        self.send(self.address, call('initialize(uint160)', ['uint160'], 2**96))
        for address in [A, B]:
            self.approve(address, manager, 10**22)
        fields = '(address,address,uint24,int24,int24,uint256,uint256,uint256,uint256,address,uint256)'
        self.send(manager, call(f'mint({fields})', [fields],
                                (A, B, FEE, -600, 600, 10**22, 10**22, 0, 0, account, 2**64)))
        rpc('evm_setAutomine', False)

    def send(self, to, data):
        tx = dict(data=data, gas=hex(15_000_000))
        tx['from'] = self.account
        if to:
            tx['to'] = to
        txid = self.rpc('eth_sendTransaction', tx)
        receipt = self.rpc('eth_getTransactionReceipt', txid)
        if receipt is None:
            self.rpc('evm_mine')
            receipt = self.rpc('eth_getTransactionReceipt', txid)
        if receipt['status'] != '0x1':
            raise AssertionError((to, data[:10], receipt))
        return receipt

    def deploy(self, name, pin, args=()):
        root = Path(os.environ['RUNNER_TEMP']) / 'package/artifacts/contracts'
        if name == 'QuoterV2':
            root /= 'lens'
        artifact = json.loads((root / f'{name}.sol/{name}.json').read_text())
        data = artifact['bytecode'] + encode(['address'] * len(args), args).hex()
        address = self.send(None, data)['contractAddress']
        if pin:
            code = self.rpc('eth_getCode', address, 'latest')
            # The factory's NoDelegateCall guard embeds its deployment address.
            self.rpc('anvil_setCode', pin, code.replace(address[2:], pin[2:]))
        return address

    def read(self, to, data, block='latest'):
        return self.rpc('eth_call', dict(to=to, data=data), block)

    def lookup(self, a, b):
        return call('getPool(address,address,uint24)', ['address', 'address', 'uint24'], a, b, FEE)

    def quote(self, a, b, amount):
        fields = '(address,address,uint256,uint24,uint160)'
        return call(f'quoteExactInputSingle({fields})', [fields], (a, b, amount, FEE, 0))

    def approve(self, token, spender, amount):
        self.send(token, call('approve(address,uint256)', ['address', 'uint256'], spender, amount))

    def balance(self, token):
        return int(self.read(token, call('balanceOf(address)', ['address'], self.account)), 16)

    def swap(self, a, b, amount, minimum, deadline):
        fields = '(address,address,uint24,address,uint256,uint256,uint256,uint160)'
        return call(f'exactInputSingle({fields})', [fields], (a, b, FEE, self.account, deadline, amount, minimum, 0))

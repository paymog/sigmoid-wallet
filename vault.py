"""Local ERC-4626 fixture with a mutable rate, fee and transaction switch."""
from eth_utils import keccak

from uniswap import A as ASSET, B as VAULT, call, dispatch_code, token


def code():
    # Slots 0..5: assets per lot, shares per lot, net bps, cap, supply, paused.
    # Share balances use address slots. Quantities in this fixture fit in 128 bits.
    ret = '60005260206000f3'
    amount = '600435'
    receiver = '602435'
    to_shares = '600054600154' + amount + '0204'
    to_assets = '600154600054' + amount + '0204'
    net = '61271090' + '6002540204'
    asset = '73' + ASSET[2:]
    guard = '1561000057'
    active = '60055415' + guard

    def topic(signature):
        return '7f' + keccak(text=signature).hex()

    def transfer(signature, args, size):
        selector = '63' + keccak(text=signature)[:4].hex() + '60e01b600052'
        return selector + args + f'6020606060{size:02x}60006000' + asset + '5af1' + guard + '606051' + guard

    # Keep output at memory offset 128 across the asset call and event logs.
    output = '608051'
    move = topic('Transfer(address,address,uint256)') + '60206080a3'
    deposit = active + '600354' + amount + '1115' + guard + to_shares + net + '608052'
    deposit += transfer('transferFrom(address,address,uint256)', '3360045230602452' + amount + '604452', 100)
    deposit += output + receiver + '5401' + receiver + '55' + output + '60045401600455'
    deposit += receiver + '6000' + move + amount + '600052' + output + '602052'
    deposit += receiver + '33' + topic('Deposit(address,address,uint256,uint256)') + '60406000a3'
    redeem = active + '6044353314' + guard + amount + '33541015' + guard + to_assets + net + '608052'
    redeem += amount + '3354033355' + amount + '60045403600455'
    redeem += transfer('transfer(address,uint256)', receiver + '600452' + output + '602452', 68)
    redeem += amount + '602052600033' + topic('Transfer(address,address,uint256)') + '60206020a3'
    redeem += output + '60005233' + receiver + '33' + topic('Withdraw(address,address,address,uint256,uint256)') + '60406000a4'
    return dispatch_code({
        'asset()': asset + ret,
        'decimals()': '6008' + ret,
        'totalSupply()': '600454' + ret,
        'totalAssets()': '6370a0823160e01b600052306004526020600060246000' + asset + '5afa' + guard + '60206000f3',
        'balanceOf(address)': amount + '54' + ret,
        'maxDeposit(address)': '600354' + ret,
        'maxRedeem(address)': amount + '54' + ret,
        'convertToShares(uint256)': to_shares + ret,
        'convertToAssets(uint256)': to_assets + ret,
        'previewDeposit(uint256)': to_shares + net + ret,
        'previewRedeem(uint256)': to_assets + net + ret,
        'deposit(uint256,address)': deposit + output + ret,
        'redeem(uint256,address,address)': redeem + output + ret,
    })


def set_slot(rpc, address, key, value):
    rpc('anvil_setStorageAt', address, hex(key), f'0x{value:064x}')


def configure(rpc, assets=1, shares=1, fee=0, cap=10**24, paused=False):
    for i, value in enumerate([assets, shares, 10000 - fee, cap]):
        set_slot(rpc, VAULT, i, value)
    set_slot(rpc, VAULT, 5, paused)
    rpc('evm_mine')


def install(rpc, account):
    rpc('anvil_setCode', ASSET, token(6))
    rpc('anvil_setCode', VAULT, code())
    set_slot(rpc, ASSET, int(account, 16), 10**26)
    configure(rpc)


def deposit(account, amount):
    return call('deposit(uint256,address)', ['uint256', 'address'], amount, account)


def redeem(account, amount):
    return call('redeem(uint256,address,address)', ['uint256', 'address', 'address'], amount, account, account)

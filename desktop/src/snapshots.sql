INSERT INTO profiles VALUES
 ('Bitcoin','btc','signet','tb1q022amqf3jv7mg744rcjmst222dfazqvmurt943','m/84''/1''/0'''),
 ('Ethereum','eth','sepolia','0x9858EfFD232B4033E47d90003D41EC34EcaEda94','m/44''/60''/0''/0/0'),
 ('Hyperliquid','hype','testnet','0x9858EfFD232B4033E47d90003D41EC34EcaEda94','m/44''/60''/0''/0/0'),
 ('New','sol','devnet','HAgk14JpMQLgt6rVgv7cBQFJWFto5Dqxi472uT3DKpqk','m/44''/501''/0''/0'''),
 ('Solana','sol','devnet','HAgk14JpMQLgt6rVgv7cBQFJWFto5Dqxi472uT3DKpqk','m/44''/501''/0''/0''');
CREATE TABLE checkpoints(name,tip);
INSERT INTO checkpoints VALUES('Bitcoin',printf('%064x',123));
CREATE TABLE ledger(name,txid,vout,sats,address,depth,status,spender);
INSERT INTO ledger VALUES
 ('Bitcoin',printf('%064x',1),0,123456789,'tb1q022amqf3jv7mg744rcjmst222dfazqvmurt943',4,'confirmed',NULL),
 ('Bitcoin',printf('%064x',2),1,99,'tb1q022amqf3jv7mg744rcjmst222dfazqvmurt943',0,'pending',NULL);
CREATE TABLE tracked(name,txid,inputs,prior,depth,pool,rival,confirmed);
INSERT INTO tracked VALUES('Bitcoin',printf('%064x',3),'[]',0,0,0,printf('%064x',4),1);
CREATE TABLE reservations(network,txid,vout,plan);
CREATE TABLE evm_accounts(name,genesis,tip,balance,nonce,base,coverage);
INSERT INTO evm_accounts VALUES('Ethereum',printf('0x%064x',12),printf('0x%064x',100),'18446744073709551617','7','8','incomplete'),
 ('Hyperliquid',printf('0x%064x',15),printf('0x%064x',200),'0','7','8','complete');
ALTER TABLE evm_accounts ADD COLUMN refreshed_at INTEGER;
UPDATE evm_accounts SET refreshed_at=1735689599 WHERE name='Ethereum';
CREATE TABLE evm_blocks(name,height,hash);
INSERT INTO evm_blocks VALUES('Ethereum',18500000,printf('0x%064x',100)),('Hyperliquid',7984,printf('0x%064x',200));
CREATE TABLE evm_transfers(name,height,idx,txid,sender,recipient,wei);
INSERT INTO evm_transfers VALUES('Ethereum',18500000,1,printf('0x%064x',9),'0x9858EfFD232B4033E47d90003D41EC34EcaEda94',NULL,'18446744073709551617');
CREATE TABLE erc20(name,id,domain,genesis,contract,scale,units,block);
INSERT INTO erc20 VALUES('Ethereum','coin','eth:sepolia',printf('0x%064x',12),'0xabababababababababababababababababababab','-','18446744073709551617',printf('0x%064x',95)),
 ('Ethereum','coin','eth:sepolia',printf('0x%064x',12),'0xcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd','18','18446744073709551617',printf('0x%064x',98));
CREATE TABLE sol_accounts(name PRIMARY KEY,balance,hash,expiry,coverage);
INSERT INTO sol_accounts VALUES('Solana','1030000000','HAgk14JpMQLgt6rVgv7cBQFJWFto5Dqxi472uT3DKpqk','550','complete');
CREATE TABLE sol_history(name,idx,signature,slot,status);
INSERT INTO sol_history VALUES('Solana',1,printf('%088d',55),502,'ok');
CREATE TABLE spl(name,id,network,mint,account,scale,units,refreshed_at INTEGER);
INSERT INTO spl VALUES('Solana','coin','devnet','So11111111111111111111111111111111111111112','acct','6','1234567',1740787200);
CREATE TABLE hyper_snapshots(name,token,idx,units,escrow,coverage);
INSERT INTO hyper_snapshots VALUES('Hyperliquid','HYPE:0x7317beb7cceed72ef0b346074cc8e7ab','1','230000000','6000','incomplete');
CREATE TABLE hyper_history(name,time,hash,sender,destination,amount);
INSERT INTO hyper_history VALUES('Hyperliquid',1700000000000,printf('0x%064x',98),'0x9858EfFD232B4033E47d90003D41EC34EcaEda94',printf('0x%040x',5),'2.3');

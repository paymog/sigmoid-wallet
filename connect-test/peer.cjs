// SignClient 2.26.2 engine: wc_proposeSession {pairingTopic, sessionProposal}
// carries wc_sessionPropose {relays, proposer, requiredNamespaces, optionalNamespaces, expiryTimestamp}.
// wc_approveSession bundles sessionProposalResponse and sessionSettlementRequest;
// the client also receives these separately via irn_subscription {id,data:{topic,message,publishedAt}}.
// Core subscribes with irn_subscribe {topic} and publishes {topic,message,ttl,tag,prompt}.
// wc_sessionRequest puts expiryTimestamp inside request, alongside method and params.
const net = require('node:net');
const fs = require('node:fs');
const connect = net.Socket.prototype.connect;
net.Socket.prototype.connect = function (...args) {
  const {host} = Array.isArray(args[0]) ? args[0][0] : net._normalizeArgs(args)[0];
  if (host !== '127.0.0.1') throw Error('Non-loopback connection');
  return connect.apply(this, args);
};
const { SignClient } = require('@walletconnect/sign-client');

async function main() {
  const [relayUrl, path] = process.argv.slice(2);
  const client = await SignClient.init({
    relayUrl, projectId: 'a'.repeat(32), telemetryEnabled: false, logger: 'silent',
    metadata: {name: 'Loopback', description: 'Test', url: 'https://example.invalid', icons: []},
  });
  const {uri, approval} = await client.connect({
    optionalNamespaces: {eip155: {chains: ['eip155:1','eip155:11155111'], methods: ['eth_sendTransaction','eth_signTypedData_v4'], events: []}},
  });
  fs.writeFileSync(path, uri, {mode: 0o600});
  console.log('ready');
  const session = await approval();
  client.on('session_delete', ({topic}) => process.exit(topic === session.topic ? 0 : 1));
  console.log(JSON.stringify({namespaces: session.namespaces, expiry: session.expiry}));
  for await (const line of require('node:readline').createInterface({input: process.stdin})) {
    const sent = new Promise(resolve => client.once('session_request_sent', resolve));
    client.request({
      topic: session.topic, chainId: 'eip155:11155111', request: JSON.parse(line),
    }).then(result => console.log(JSON.stringify({result})), error => console.log(JSON.stringify({error: error.code})));
    await sent;
    console.log('sent');
  }
}
main().catch(e => { console.error(e.name); process.exit(1); });

import Base
import ./build.bend as B
import ./durable.bend as D
import ./shape.bend as H

def build(valid: Bool, net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +p: D.Payment, b: H.Budget) -> D.Decision:
  match valid:
    case False{}: Fail{"Invalid or overlapping Solana accounts, nonce or amount"}
    case True{}: D.decide(D.accounts(p), net, payer, account, value, D.message(payer, account, value, p, b))

def prepare(net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +p: D.Payment, +b: H.Budget) -> D.Decision:
  build(D.valid(payer, account, value, p, b), net, payer, account, value, p, b)

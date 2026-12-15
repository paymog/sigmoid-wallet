import Base
import ./intent.bend as I
import ./LAWS.bend as L
import ./PROOF.bend as P
import bend-kit-int@0.2.0.0/int.bend as Int

law offline_action:
  for +mainnet: Bool
  for +recipient: String
  for +amount: String
  for +time: Int.U64
  {I.unsigned(I.SpotSend{mainnet, recipient, amount, time}) ==
    "{\"type\":\"spotSend\",\"hyperliquidChain\":" ++ String.quote(L.chain_spec(mainnet)) ++ ",\"signatureChainId\":\"0x66eee\",\"token\":" ++ String.quote(L.token_spec(mainnet)) ++ ",\"destination\":" ++ String.quote(recipient) ++ ",\"amount\":" ++ String.quote(amount) ++ ",\"time\":" ++ Int.U64.show_radix(10, time) ++ "}" : String} &
  {I.review(I.SpotSend{mainnet, recipient, amount, time}) == L.display_spec(mainnet, recipient, amount, time) : String}

def offline_action(mainnet, recipient, amount, time):
  match mainnet:
    case True{}:
      ({==}, P.displayed(True{}, recipient, amount, time))
    case False{}:
      ({==}, P.displayed(False{}, recipient, amount, time))

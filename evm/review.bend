import Base
import ./intent.bend as Intent
import ../amount.bend as Amount

def Octets() -> Data:
  Intent.Octets

def decimal(xs: Octets) -> String:
  Amount.decimal(xs)

def scope(plan: Intent.Plan) -> String:
  Intent.Plan{_, _, network, _} = plan
  Intent.scope(network)

def lines(hex: Octets -> String, plan: Intent.Plan) -> List<&2, String>:
  Intent.Plan{_, _, +network, t} = plan
  Intent.Transfer{_, nonce, tip, cap, gas, to, value} = t
  ["Destination: 0x" ++ hex(to),
   "Network: " ++ Intent.name(network),
   "Amount (" ++ Intent.symbol(network) ++ "): " ++ decimal(value) ++ " wei",
   "Nonce: " ++ decimal(nonce),
   "Gas limit: " ++ decimal(gas),
   "Max priority fee: " ++ decimal(tip) ++ " wei/gas",
   "Max fee: " ++ decimal(cap) ++ " wei/gas",
   "Empty calldata can still execute code at the destination."]

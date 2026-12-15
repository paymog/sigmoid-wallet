import Base
import ./intent.bend as I

def accepts(mainnet: Bool, token: String, decimals: Nat) -> Bool:
  String.eq(I.token(mainnet), token) && Nat.is_eq(decimals, 8n)

import Base

def program() -> String:
  "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"

def accepts(mint: String, owner: String, decimals: String, actual_mint: String, actual_owner: String, actual_decimals: String) -> Bool:
  String.eq(mint, actual_mint) && (String.eq(owner, actual_owner) && String.eq(decimals, actual_decimals))

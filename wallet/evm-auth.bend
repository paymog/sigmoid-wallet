import Base
import ../evm/intent.bend as I
import ../evm/wire.bend as Wire

def authorize(sender: String, recovered: String, payload: I.Octets, signature: I.Octets, raw: I.Octets) -> Bool:
  String.eq(sender, recovered) && I.equal_bytes(Wire.signed_packet(payload, signature), raw)

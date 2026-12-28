import Base
import ../decoding.bend as D

def destination() -> D.Octets:
  [229n, 146n, 66n, 122n, 10n, 236n, 233n, 45n, 227n, 237n, 238n, 31n, 24n, 224n, 21n, 124n, 5n, 134n, 21n, 100n]

def router() -> String: "0x" ++ D.hex_encode(destination())
def factory() -> String: "0x1f98431c8ad98523631ae4a59f267346ea31f984"
def quoter() -> String: "0x61ffe014ba17989e743c5f6cb21bf9697530b21e"

import Base
import ./evm/typed-cli.bend as Cli
import ./evm/typed.bend as T
import ./preimage.bend as P
import ./keys.bend as Keys

def main() -> IO(Unit):
  do IO<Unit>:
    doc : T.Document <- Cli.read()
    data : T.Bytes <- P.preimage(~Keys.keccak, T.signing(doc))
    IO.print(Keys.hex(data))

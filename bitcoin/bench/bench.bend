# Transaction benchmark: N parse-then-serialize rounds of a SegWit transaction (see README.md).
import Base
import bend-kit-time@0.3.0.6/time.bend as Time
import ../tx.bend as Tx
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

def start(m: Maybe<&1, Bytes.Bytes>) -> Bytes.Bytes:
  match m:
    case None{}:
      Bytes.new(0)
    case Some{b}:
      b

def again(m: Maybe<&2, Tx.Tx>) -> Bytes.Bytes:
  match m:
    case None{}:
      Bytes.new(0)
    case Some{+tx}:
      Tx.serialize.bytes(tx)

# Each round parses what the round before serialized.
def rounds(n: Nat, b: Bytes.Bytes) -> Bytes.Bytes:
  match n:
    case 0n:
      b
    case 1n+k:
      rounds(k, again(Tx.parse.bytes(b)))

def run(b: Bytes.Bytes) -> IO(Bytes.Bytes):
  do IO<Bytes.Bytes>:
    return b

def lap(t0: Time.Duration, t1: Time.Duration, b: Bytes.Bytes) -> IO(Unit):
  IO.print("roundtrip\t" ++ Time.Duration.show_ms(Time.Duration.sub(t1, t0)) ++ "\t" ++ Bytes.to_hex(b))

def main() -> IO(Unit):
  do IO<Unit>:
    t0 : Time.Duration <- Time.mono()
    b : Bytes.Bytes <- run(rounds(10000n, start(Bytes.from_hex("01000000000102fff7f7881a8099afa6940d42d1e7f6362bec38171ea3edf433541db4e4ad969f00000000494830450221008b9d1dc26ba6a9cb62127b02742fa9d754cd3bebf337f7a55d114c8e5cdd30be022040529b194ba3f9281a99f2b1c0a19c0489bc22ede944ccf4ecbab4cc618ef3ed01eeffffffef51e1b804cc89d182d279655c3aa89e815b1b309fe287d9b2b55d57b90ec68a0100000000ffffffff02202cb206000000001976a9148280b37df378db99f66f85c95a783a76ac7a6d5988ac9093510d000000001976a9143bde42dbee7e4dbe6a21b2d50ce2f0167faa815988ac000247304402203609e17b84f6a7d30c80bfa610b5b4542f32a8a0d5447a12fb1366d7f01cc44a0220573a954c4518331561406f90300e8f3358f51928d43c212a8caed02de67eebee0121025476c2e83188368da1ff3e292e7acafcdb3566bb0ad253f62fc70f07aeeb635711000000"))))
    t1 : Time.Duration <- Time.mono()
    lap(t0, t1, b)

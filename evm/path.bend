import Base
import ../bitcoin/bip32.bend as Bip

def valid(path: List<&2, Bip.Step>) -> Bool:
  match path:
    case Con{Bip.Step{44n, True{}}, Con{Bip.Step{60n, True{}}, Con{Bip.Step{_, True{}}, Con{Bip.Step{0n, False{}}, Con{Bip.Step{_, False{}}, Nil{}}}}}}:
      True{}
    case _:
      False{}

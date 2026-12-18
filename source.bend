import Base
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

def entropy.words(n: U32) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./effs/entropy.c"
  import "./effs/entropy.js"

def tty.read(n: U32, generated: Array<U32>) -> IO(Result<&1, &1, U32 & String, String & String>):
  import "./effs/hidden.c"
  import "./effs/hidden.js"

def prompt(bytes: Bytes.Bytes) -> IO(String & String):
  Bytes.Bytes{n, words} = bytes
  IO.try(String & String, tty.read(n, words))

def secrets() -> IO(String & String):
  prompt(Bytes.from_string(""))

def confirm(words: String) -> IO(Unit):
  do IO<Unit>:
    _ : String & String <- prompt(Bytes.from_string(words))
    return Unit{}


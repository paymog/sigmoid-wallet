import Base

def entropy.words(n: U32) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./effs/entropy.c"
  import "./effs/entropy.js"

def tty.read(generated: String) -> IO(Result<&1, &1, U32 & String, String & String>):
  import "./effs/hidden.c"
  import "./effs/hidden.js"

def secrets() -> IO(String & String):
  do IO<String & String>:
    r : Result<&1, &1, U32 & String, String & String> <- tty.read("")
    IO.pass(String & String, r)


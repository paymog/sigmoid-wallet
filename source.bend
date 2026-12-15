import Base

def tty.read() -> IO(Result<&1, &1, U32 & String, String & String>):
  import "./effs/hidden.c"
  import "./effs/hidden.js"

def secrets() -> IO(String & String):
  do IO<String & String>:
    r : Result<&1, &1, U32 & String, String & String> <- tty.read()
    IO.pass(String & String, r)


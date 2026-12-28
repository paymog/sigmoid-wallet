import Base

def recover.words(n: U32, data: Array<U32>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./recover.c"
  import "./recover.js"

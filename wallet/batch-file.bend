import Base
import bend-kit-files@0.5.0.0/files.bend as Fs
import ./batch.bend as Batch
import ./store.bend as Store
import ../input.bend as Input

def read_batch(-T: Data, pair: File & Result<&1, &1, U32 & String, String>, size: U32, parse: String -> Result<&2, &2, String, T>) -> IO(T & String):
  (f, result) = pair
  do IO<T & String>:
    File.close(f)
    +csv : String <- IO.pass(String, result)
    rows : T <- Input.accepted(T, parse(csv))
    Input.check(Nat.is_eq(String.length(csv), U32.to_nat(size)), "Incomplete or non-ASCII batch")
    return (rows, csv)

def batch(-T: Data, info: Fs.Info, path: String, parse: String -> Result<&2, &2, String, T>) -> IO(T & String):
  match info:
    case Fs.Info{Fs.Regular{}, (0, +size), _}:
      do IO<T & String>:
        Input.check(U32.is_le(size, 24576), "Batch exceeds 24 KiB")
        f : File <- IO.try(File, File.open(path, "r"))
        pair : File & Result<&1, &1, U32 & String, String> <- File.read(f, 24577)
        read_batch(T, pair, size, parse)
    case _: IO.die(T & String, 1, "Expected a regular batch file up to 24 KiB")

def csv(-T: Data, +path: String, parse: String -> Result<&2, &2, String, T>) -> IO(T & String):
  do IO<T & String>:
    info : Fs.Info <- IO.try(Fs.Info, Fs.stat(path))
    batch(T, info, path, parse)

def load(path: String, asset: Batch.Asset, network: String) -> IO(Batch.Rows & String):
  csv(Batch.Rows, path, text => Batch.parse(text, asset, network))

def save(+db: U32, id: String, text: String, change: String) -> IO(Unit):
  do IO<Unit>:
    Store.execute(db, "CREATE TABLE IF NOT EXISTS batches(plan TEXT PRIMARY KEY,csv TEXT NOT NULL,change_hex TEXT NOT NULL)", [])
    Store.execute(db, "INSERT INTO batches VALUES(?,?,?)", [id, text, change])

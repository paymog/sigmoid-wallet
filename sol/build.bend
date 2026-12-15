import Base
import ./intent.bend as Intent
import ../amount-word.bend as Amount
import bend-kit-int@0.2.0.0/int.bend as Int

def Bytes() -> Data:
  List<&2, Nat>

def little(value: Int.U64) -> Bytes:
  Int.U64{word} = value
  List.reverse(&2, Nat, Amount.octets(8n, word, []))

def instruction(value: Int.U64) -> Bytes:
  1n <> Intent.transfer.bytes(2n, 1n, little(value), [])

def message(payer: Bytes, recipient: Bytes, block: Bytes, value: Int.U64) -> Bytes:
  1n <> 0n <> 1n <> 3n <> List.append(&2, Nat, payer, List.append(&2, Nat, recipient, List.append(&2, Nat, List.replicate(Nat, 32n, 0n), List.append(&2, Nat, block, instruction(value)))))

def unsigned(message: Bytes) -> Bytes:
  1n <> List.append(&2, Nat, List.replicate(Nat, 64n, 0n), message)

def scope(mainnet: Bool) -> String:
  Bool.pick(String, mainnet, "sol:mainnet", "sol:devnet")

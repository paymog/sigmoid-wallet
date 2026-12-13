# Transaction benchmark

This times 10,000 parse-then-serialize rounds of a SegWit transaction in Bend, Rust, JavaScript (Bun), and Python.

## Run

```sh
python3 run.py      # 3 runs per variant, median
python3 run.py 5    # 5 runs
```

You need `bend`, `cargo`, `bun`, and `uv`. Cargo fetches the `bitcoin` crate, `bun install --frozen-lockfile` fetches `bitcoinjs-lib` into `node_modules/`, and `uv` fetches `python-bitcoinlib`. Binaries go to `out/`. Git ignores both. The run exits non-zero if a build fails or two languages print different text.

## Input

The transaction is the native P2WPKH example from BIP143: 343 octets, 2 inputs (one with a witness), and 2 outputs. Each round parses the octets that the round before serialized, so no round can be skipped. Every program prints the final octets in hex as its checksum, and they equal the input.

- **Bend**: `Tx.serialize.bytes` of `Tx.parse.bytes`.
- **Rust**: the `bitcoin` crate 0.32, `consensus::encode::deserialize` and `serialize`.
- **Bun**: `bitcoinjs-lib` 6.1.7, `Transaction.fromBuffer` and `toBuffer`.
- **Python**: `python-bitcoinlib` 0.12.2, `CTransaction.deserialize` and `serialize`.
- **C** is left out. The C standard library has no Bitcoin codec, and Homebrew packages no C library for one.

## Results

M4 Pro, macOS 27.2.1, arm64, 2026-12-10. Median of three runs (`python3 run.py`).

| variant | ms | µs/round | vs fastest |
|---:|---:|---:|---:|
| Rust | 5.1 | 0.51 | 1.0x |
| Bun | 18.5 | 1.85 | 3.6x |
| Python | 124.7 | 12.47 | 24.3x |
| Bend | 207.6 | 20.76 | 40.4x |

Bend parses a list of `Nat` octets, one list cell per octet, and converts to and from `Bytes` through a `String`. Rust and Bun work on byte arrays.

Versions: Bend 2.0.40, Rust 1.100.1 (`bitcoin` 0.32.102), Bun 1.4.4, Python 3.15.2.

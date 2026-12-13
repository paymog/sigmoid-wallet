#!/usr/bin/env python3
"""Build and run the transaction benchmark; print a markdown table. See README.md."""
import os, statistics, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "out"
RUNS = int(sys.argv[1]) if len(sys.argv) > 1 else 3
N = 10000
ENV = {**os.environ, "BEND_NO_TELEMETRY": "1"}

VARIANTS = {
    "Rust": (
        ["cargo", "build", "-q", "--release", "--manifest-path", "rs/Cargo.toml", "--target-dir", OUT / "rs"],
        [OUT / "rs" / "release" / "bench"],
    ),
    "Bun": (None, ["bun", "bench.ts"]),
    "Python": (None, ["uv", "run", "-q", "--with", "python-bitcoinlib==0.12.2", "python3", "bench.py"]),
    "Bend": (["bend", "bench.bend", "-o", OUT / "bend"], [OUT / "bend"]),
}


def main():
    OUT.mkdir(exist_ok=True)
    if subprocess.run(["bun", "install", "--frozen-lockfile"], cwd=HERE, env=ENV, capture_output=True).returncode != 0:
        sys.exit("bun install failed")
    table, checks = {}, {}
    for name, (build, run) in VARIANTS.items():
        if build:
            b = subprocess.run(build, cwd=HERE, env=ENV, capture_output=True, text=True)
            if b.returncode != 0:
                sys.exit(f"build failed: {name}\n{b.stderr or b.stdout}")
        times = []
        for _ in range(RUNS):
            r = subprocess.run(run, cwd=HERE, env=ENV, capture_output=True, text=True)
            if r.returncode != 0:
                sys.exit(f"{name} failed:\n{r.stderr or r.stdout}")
            op, ms, check = r.stdout.strip().split("\t")
            times.append(float(ms))
            checks.setdefault(name, check)
            if checks[name] != check:
                sys.exit(f"{name}: checksum changed between runs")
        table[name] = statistics.median(times)
        print(f"ran {name}", file=sys.stderr)
    if len(set(checks.values())) != 1:
        sys.exit(f"checksum mismatch: {checks}")
    print(f"checksum {next(iter(checks.values()))}", file=sys.stderr)
    best = min(table.values())
    print("| variant | ms | µs/round | vs fastest |")
    print("|---:|---:|---:|---:|")
    for n, t in table.items():
        print(f"| {n} | {t:,.1f} | {t * 1000 / N:,.2f} | {t / best:.1f}x |")


if __name__ == "__main__":
    main()

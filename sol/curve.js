function spl_curve(words) {
  if (words.length < 8) return io_fail(22);
  const p = (1n << 255n) - 19n;
  const d = 37095705934669439343138083508754565189542113879843219016388785533085940283555n;
  let y = 0n;
  for (let i = 7; i >= 0; --i) y = (y << 32n) | BigInt(words[i] >>> 0);
  y &= (1n << 255n) - 1n;
  const yy = y * y % p;
  let base = (yy + p - 1n) * (d * yy + 1n) % p;
  let symbol = 1n;
  for (let k = (p - 1n) / 2n; k; k >>= 1n) {
    if (k & 1n) symbol = symbol * base % p;
    base = base * base % p;
  }
  return io_done(symbol === p - 1n ? 0 : 1);
}
io_eff(CID(spl.curve), spl_curve);

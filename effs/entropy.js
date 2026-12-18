function entropy_words(n) {
  if (n !== 16 && n !== 32) return io_fail(22);
  const words = new Uint32Array(n / 4);
  try {
    crypto.getRandomValues(words);
    return io_done(io_tup(n, Array.from(words)));
  } catch {
    return io_fail(5);
  } finally {
    words.fill(0);
  }
}

io_eff(CID(entropy.words), entropy_words);

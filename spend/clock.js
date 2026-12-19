function sigmoid_now() {
  return Math.floor(Date.now() / 1000);
}

io_eff(CID(now), sigmoid_now);

// Bend runs effects synchronously. The child can dispatch signals while it waits for the TTY.
async function hidden_tty(parent, creating) {
  const fs = require('node:fs');
  const ffi = require('bun:ffi');
  const mac = process.platform === 'darwin';
  if ((!mac && process.platform !== 'linux') || !['arm64', 'x64'].includes(process.arch)) return 1;
  const i = 'i32', p = 'ptr';
  const errnoName = mac ? '__error' : '__errno_location';
  const lib = ffi.dlopen(mac ? 'libSystem.dylib' : 'libc.so.6', {
    tcgetattr: {args: [i, p], returns: i},
    tcsetattr: {args: [i, i, p], returns: i},
    tcgetpgrp: {args: [i], returns: i},
    getpgrp: {args: [], returns: i},
    getppid: {args: [], returns: i},
    sigemptyset: {args: [p], returns: i},
    sigaddset: {args: [p, i], returns: i},
    pthread_sigmask: {args: [i, p, p], returns: i},
    read: {args: [i, p, 'u64'], returns: 'i64'},
    [errnoName]: {args: [], returns: p},
  });
  const s = lib.symbols;
  const errno = () => ffi.read.i32(s[errnoName](), 0);
  const phrase = new Uint8Array(513), pass = new Uint8Array(513);
  const saved = new Uint8Array(128);
  let fd, restore = false, interrupted = false;
  const stopped = () => interrupted || s.getppid() !== parent;
  const signals = ['SIGHUP', 'SIGINT', 'SIGQUIT', 'SIGTERM', 'SIGTSTP', 'SIGTTIN', 'SIGTTOU'];
  for (const sig of signals) process.on(sig, () => { interrupted = true; });

  async function line(prompt, buf) {
    if (stopped() || fs.writeSync(fd, prompt) !== prompt.length) return -1;
    const ptr = ffi.ptr(buf);
    while (!stopped() && s.tcgetpgrp(fd) === s.getpgrp()) {
      const n = Number(s.read(fd, ptr, BigInt(buf.length)));
      if (n < 0 && errno() === (mac ? 35 : 11)) {
        await Bun.sleep(25);
        continue;
      }
      if (n <= 0 || buf[n - 1] !== 10 || fs.writeSync(fd, '\n') !== 1) return -1;
      return n;
    }
    return -1;
  }

  try {
    let a, b;
    try {
      if (stopped()) return 1;
      const {O_RDWR, O_NOCTTY, O_NONBLOCK} = fs.constants;
      fd = fs.openSync('/dev/tty', O_RDWR | O_NOCTTY | O_NONBLOCK);
      if (s.tcgetpgrp(fd) !== s.getpgrp() || s.tcgetattr(fd, ffi.ptr(saved)) !== 0) return 1;
      const hidden = saved.slice();
      const flags = new DataView(hidden.buffer);
      const lflag = mac ? 24 : 12;
      const inputClear = mac ? 0x2e8 : 0x6e8;
      const echo = mac ? 0x18 : 0x48;
      const canonical = mac ? 0x100 : 2;
      const localClear = mac ? 0x80000c18 : 0x180c8;
      flags.setUint32(0, (flags.getUint32(0, true) & ~inputClear) | 0x100, true);
      flags.setUint32(lflag, (flags.getUint32(lflag, true) & ~localClear) | (mac ? 0x180 : 3), true);
      hidden[mac ? 32 : 21] = 4; // VEOF
      hidden[mac ? 40 : 17] = 3; // VINTR
      restore = true;
      if (s.tcsetattr(fd, 2, ffi.ptr(hidden)) !== 0 || // TCSAFLUSH
          s.tcgetattr(fd, ffi.ptr(hidden)) !== 0 ||
          (flags.getUint32(lflag, true) & (echo | canonical)) !== canonical) return 1;
      if (creating) {
        const expected = fs.readFileSync(0);
        try {
          fs.writeSync(fd, 'Write these words down privately. Every passphrase selects a different wallet. Back it up separately if used.\n');
          if (fs.writeSync(fd, expected) !== expected.length) return 1;
          a = await line('\nRetype all words: ', phrase);
          if (a !== expected.length + 1 || !expected.equals(phrase.subarray(0, a - 1))) return 1;
        } finally {
          expected.fill(0);
        }
      } else {
        a = await line('Mnemonic: ', phrase);
        if (a <= 1) return 1;
        b = await line('Passphrase (optional): ', pass);
        if (b <= 0) return 1;
      }
    } finally {
      if (fd !== undefined) {
        let status = 0;
        if (restore) {
          const mask = new Uint8Array(128);
          const blocked = s.sigemptyset(mask) === 0 && s.sigaddset(mask, 22) === 0 &&
            s.pthread_sigmask(mac ? 1 : 0, mask, null) === 0; // SIGTTOU, SIG_BLOCK
          do { status = s.tcsetattr(fd, 2, ffi.ptr(saved)); } while (blocked && status < 0 && errno() === 4);
        }
        fs.closeSync(fd);
        if (status < 0) throw new Error('Cannot restore terminal');
      }
    }
    if (stopped()) return 1;
    if (creating) return 0;
    return fs.writeSync(1, phrase, 0, a) === a && fs.writeSync(1, pass, 0, b) === b ? 0 : 1;
  } finally {
    phrase.fill(0);
    pass.fill(0);
    lib.close();
  }
}

function hidden_read(n, words) {
  if (n > 512 || n > words.length * 4) return io_fail(22);
  const generated = Buffer.alloc(n);
  for (let j = 0; j < n; j++) generated[j] = words[j >> 2] >>> (8 * (j % 4));
  words.fill(0);
  let output;
  // Keep the session leader alive until the foreground reader restores echo.
  const signals = ['SIGINT', 'SIGQUIT', 'SIGTSTP'];
  const interrupt = () => { process.exitCode = 1; };
  for (const signal of signals) process.on(signal, interrupt);
  try {
    const child = Bun.spawnSync({
      cmd: [process.execPath, '-e', `(${hidden_tty})(${process.pid},${n > 0}).then(code => process.exit(code), () => process.exit(1))`],
      stdin: n ? generated : 'ignore', stdout: 'pipe', stderr: 'ignore',
    });
    output = child.stdout;
    if (!child.success) return io_fail(5);
    if (n) return io_done(io_tup('', ''));
    const split = output.indexOf(10);
    if (split <= 0 || output.at(-1) !== 10 || output.includes(0)) return io_fail(5);
    const utf8 = new TextDecoder('utf-8', {fatal: true, ignoreBOM: true});
    return io_done(io_tup(utf8.decode(output.subarray(0, split)), utf8.decode(output.subarray(split + 1, -1))));
  } catch {
    return io_fail(5);
  } finally {
    for (const signal of signals) process.off(signal, interrupt);
    output?.fill(0);
    generated.fill(0);
  }
}

io_eff(CID(tty.read), hidden_read);

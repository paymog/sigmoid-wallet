# BIP39 mnemonics: the English wordlist, word indices, and entropy with its checksum bits to indices and back.
import Base
import ./tx.bend as Tx
import ./address.bend as Addr

def split.cons(+w: String, ws: List<&2, String>) -> List<&2, String>:
  match w:
    case SNil{}:
      ws
    case SCon{+c, +t}:
      Con{SCon{c, t}, ws}

def split.char(sp: Bool, +c: Char, p: String & List<&2, String>) -> String & List<&2, String>:
  match sp:
    case True{}:
      (+w, ws) = p
      (SNil{}, split.cons(w, ws))
    case False{}:
      (+w, ws) = p
      (SCon{c, w}, ws)

def split.go(s: String) -> String & List<&2, String>:
  match s:
    case SNil{}:
      (SNil{}, Nil{})
    case SCon{Chr{+c}, t}:
      split.char(U32.is_eq(c, 32), Chr{c}, split.go(t))

# The words of s, split at single spaces. Empty words are dropped.
def split.end(p: String & List<&2, String>) -> List<&2, String>:
  (+w, ws) = p
  split.cons(w, ws)

def split(s: String) -> List<&2, String>:
  split.end(split.go(s))

def phrase.rest(ws: List<&2, String>) -> String:
  match ws:
    case Nil{}:
      ""
    case Con{+w, t}:
      " " ++ w ++ phrase.rest(t)

# The words joined by single spaces.
def phrase(ws: List<&2, String>) -> String:
  match ws:
    case Nil{}:
      ""
    case Con{+w, t}:
      w ++ phrase.rest(t)

def index.inc(m: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{+i}:
      Some{1n+i}

def index.at(hit: Bool, rest: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match hit:
    case True{}:
      Some{0n}
    case False{}:
      index.inc(rest)

# The position of w in wl, or None.
def index(wl: List<&2, String>, +w: String) -> Maybe<&2, Nat>:
  match wl:
    case Nil{}:
      None{}
    case Con{+x, t}:
      index.at(String.eq(x, w), index(t, w))

# The word at position i of wl, or None.
def word(wl: List<&2, String>, i: Nat) -> Maybe<&2, String>:
  match wl i:
    case Nil{} _:
      None{}
    case Con{+x, t} 0n:
      Some{x}
    case Con{+x, t} 1n+j:
      word(t, j)

def indices.cons(m: Maybe<&2, Nat>, r: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, List<&2, Nat>>:
  match m r:
    case Some{+i} Some{+ix}:
      Some{Con{i, ix}}
    case _ _:
      None{}

# The position of each word in wl, or None when a word is not in wl.
def indices(+wl: List<&2, String>, ws: List<&2, String>) -> Maybe<&2, List<&2, Nat>>:
  match ws:
    case Nil{}:
      Some{Nil{}}
    case Con{+w, t}:
      indices.cons(index(wl, w), indices(wl, t))

def words.cons(m: Maybe<&2, String>, r: Maybe<&2, List<&2, String>>) -> Maybe<&2, List<&2, String>>:
  match m r:
    case Some{+w} Some{+ws}:
      Some{Con{w, ws}}
    case _ _:
      None{}

# The word at each position, or None when a position is past the end of wl.
def words(+wl: List<&2, String>, ix: List<&2, Nat>) -> Maybe<&2, List<&2, String>>:
  match ix:
    case Nil{}:
      Some{Nil{}}
    case Con{+i, t}:
      words.cons(word(wl, i), words(wl, t))

# The entropy sizes that BIP39 allows: 128 to 256 bits in steps of 32.
type Strength is Data:
  S128{}
  S160{}
  S192{}
  S224{}
  S256{}

# Entropy octets for a strength.
def octets(s: Strength) -> Nat:
  match s:
    case S128{}:
      16n
    case S160{}:
      20n
    case S192{}:
      24n
    case S224{}:
      28n
    case S256{}:
      32n

# The strength with n octets of entropy, or None.
def strength(+n: Nat) -> Maybe<&2, Strength>:
  Bool.pick(Maybe<&2, Strength>, Nat.is_eq(n, 16n), Some{S128{}},
    Bool.pick(Maybe<&2, Strength>, Nat.is_eq(n, 20n), Some{S160{}},
      Bool.pick(Maybe<&2, Strength>, Nat.is_eq(n, 24n), Some{S192{}},
        Bool.pick(Maybe<&2, Strength>, Nat.is_eq(n, 28n), Some{S224{}},
          Bool.pick(Maybe<&2, Strength>, Nat.is_eq(n, 32n), Some{S256{}}, None{})))))

# Entropy and checksum bits to word indices: 11 bits per word, the most significant first.
def to_indices(ent: List<&2, Nat>, cs: List<&2, Nat>) -> List<&2, Nat>:
  +s = Tx.cat(Addr.stream(8n, ent), cs)
  Addr.values(Addr.got.val(Addr.groups(11n, Tx.len(s), s)))

# A count of words that BIP39 allows: 12 to 24 in steps of 3.
def count.ok(+n: Nat) -> Bool:
  Bool.and(Nat.is_eq(Nat.mod(n, 3n), 0n), Bool.and(Nat.is_le(12n, n), Nat.is_le(n, 24n)))

# Entropy octets and checksum bits split from word indices.
type Split is Data:
  Split{entropy: List<&2, Nat>, checksum: List<&2, Nat>}

def split.of(g: Tx.Got<List<&2, List<&2, Nat>>>) -> Split:
  match g:
    case Tx.Got{+gs, +r}:
      Split{Addr.values(gs), r}

def from_indices.ok(ok: Bool, +ix: List<&2, Nat>) -> Maybe<&2, Split>:
  match ok:
    case True{}:
      +s = Addr.stream(11n, ix)
      Some{split.of(Addr.groups(8n, Nat.mul(Nat.div(Tx.len(ix), 3n), 4n), s))}
    case False{}:
      None{}

# Word indices back to entropy and checksum bits. Refuses an index of 2048 or more and a count that BIP39 does not allow.
def from_indices(+ix: List<&2, Nat>) -> Maybe<&2, Split>:
  from_indices.ok(Bool.and(Addr.below(2048n, ix), count.ok(Tx.len(ix))), ix)

# The first n/4 bits of a SHA-256 digest: the checksum of n octets of entropy.
def checksum(+n: Nat, digest: List<&2, Nat>) -> List<&2, Nat>:
  List.take(&2, Nat, Addr.stream(8n, digest), Nat.div(n, 4n))

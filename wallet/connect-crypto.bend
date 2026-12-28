import Base
import bend-kit-bytes@0.3.3.5/bytes.bend as B
import bend-kit-crypto@0.2.3.0/crypto.bend as K
import bend-kit-base58@0.1.0.1/base58.bend as Base58
import ./result.bend as R

def wc.millis() -> IO(Result<&1,&1,U32 & String,U32>):
  import "./connect.c"

def wc.guard(file: String) -> IO(Result<&1,&1,U32 & String,U32>):
  import "./connect.c"

def wc.ballot(file: String,text: String) -> IO(Result<&1,&1,U32 & String,U32>):
  import "./connect.c"
  import "./connect.js"

def wc.uri() -> IO(Result<&1,&1,U32 & String,String>):
  import "./connect.c"

def wc.resolve(host: String) -> IO(Result<&1,&1,U32 & String,String>):
  import "./connect.c"

def wc.key(op: U32, seed: String, data: String) -> IO(Result<&1,&1,U32 & String,String>):
  import "./connect.c"
  import "./connect.js"

def key(op: U32,seed: String,data: String) -> IO(String):
  IO.try(String,wc.key(op,seed,data))

def raw(r: U32 & Array<U32>) -> B.Bytes:
  (n,a) = r
  B.Bytes{n,a}

def output(action: IO(Result<&1,&1,U32 & String,U32 & Array<U32>>)) -> IO(B.Bytes):
  do IO<B.Bytes>:
    pair : U32 & Array<U32> <- IO.try(U32 & Array<U32>,action)
    return raw(pair)

def random() -> IO(String):
  do IO<String>:
    buf : B.Bytes <- output(K.random.words(32))
    return B.to_hex(buf)

def hex(m: Maybe<&1,B.Bytes>) -> IO(String):
  match m:
    case Some{b}: IO.pure(String,B.to_string(b))
    case None{}: IO.die(String,1,"Invalid hex")

def decode(s: String) -> IO(String):
  hex(B.from_hex(s))

def hash(b: B.Bytes) -> IO(B.Bytes):
  B.Bytes{n,a} = b
  output(K.sha256.words(n,a))

def derive(b: B.Bytes,s: B.Bytes,i: B.Bytes) -> IO(B.Bytes):
  B.Bytes{n,a} = b
  B.Bytes{_,salt} = s
  B.Bytes{_,info} = i
  output(K.hkdf.words("SHA256",32,salt,n,a,0,info,32))

def cipher(bytes: B.Bytes,iv: B.Bytes,data: B.Bytes,ad: B.Bytes,enc: Bool) -> IO(Result<&1,&1,U32 & String,U32 & Array<U32>>):
  B.Bytes{kl,k} = bytes
  B.Bytes{nl,n} = iv
  B.Bytes{pl,p} = data
  B.Bytes{_,aad} = ad
  match enc:
    case True{}: K.aead.seal.words("CHACHA20-POLY1305",kl,k,nl,n,0,aad,pl,p)
    case False{}: K.aead.open.words("CHACHA20-POLY1305",kl,k,nl,n,0,aad,pl,p)

def topic(s: String) -> IO(String):
  do IO<String>:
    b : String <- decode(s)
    digest : B.Bytes <- hash(B.from_string(b))
    return B.to_hex(digest)

def shared(seed: String,peer: String) -> IO(String):
  do IO<String>:
    secret : String <- key(1,seed,peer)
    bytes : String <- decode(secret)
    result : B.Bytes <- derive(B.from_string(bytes),B.new(32),B.new(0))
    return B.to_hex(result)

def url(s: String) -> String:
  match s:
    case SNil{}: ""
    case SCon{'=',_}: ""
    case SCon{'+',t}: SCon{'-',url(t)}
    case SCon{'/',t}: SCon{'_',url(t)}
    case SCon{h,t}: SCon{h,url(t)}

def b64(s: String) -> String:
  url(B.to_base64(B.from_string(s)))

def token(+seed: String,aud: String,+now: U32) -> IO(String):
  do IO<String>:
    pub : String <- key(2,seed,"")
    did : String <- decode("ed01" ++ pub)
    sub : String <- random()
    claims : String = "{\"iss\":\"did:key:z" ++ Base58.encode(did) ++ "\",\"sub\":\"" ++ sub ++ "\",\"aud\":" ++ R.quote(aud) ++ ",\"iat\":" ++ U32.show(now) ++ ",\"exp\":" ++ U32.show(U32.add(now,86400)) ++ "}"
    +body : String = b64("{\"alg\":\"EdDSA\",\"typ\":\"JWT\"}") ++ "." ++ b64(claims)
    sig : String <- key(3,seed,body)
    signature : String <- decode(sig)
    return body ++ "." ++ b64(signature)

def seal(secret: String,text: String) -> IO(String):
  do IO<String>:
    bytes : String <- decode(secret)
    nonce : B.Bytes <- output(K.random.words(12))
    +iv : String = B.to_string(nonce)
    data : B.Bytes <- output(cipher(B.from_string(bytes),B.from_string(iv),B.from_string(text),B.new(0),True{}))
    return B.to_base64(B.append(B.from_string(SCon{Chr{0},iv}),data))

def plaintext(result: Result<&1,&1,U32 & String,U32 & Array<U32>>) -> String:
  match result:
    case Done{pair}: B.to_string(raw(pair))
    case Fail{_}: ""

def decrypt(secret: String,+s: String) -> IO(String):
  do IO<String>:
    bytes : String <- decode(secret)
    data : Result<&1,&1,U32 & String,U32 & Array<U32>> <- cipher(B.from_string(bytes),B.from_string(String.take(String.drop(s,1n),12n)),B.from_string(String.drop(s,13n)),B.new(0),False{})
    return plaintext(data)

def envelope(secret: String,+s: String) -> IO(String):
  Bool.pick(Unit -> IO(String),Nat.is_le(29n,String.length(s)) && String.starts_with(s,SCon{Chr{0},""}),
    _ => decrypt(secret,s),_ => IO.pure(String,""))(Unit{})

def decoded(secret: String,m: Maybe<&1,B.Bytes>) -> IO(String):
  match m:
    case Some{b}: envelope(secret,B.to_string(b))
    case None{}: IO.pure(String,"")

def open(secret: String,message: String) -> IO(String):
  decoded(secret,B.from_base64(message))

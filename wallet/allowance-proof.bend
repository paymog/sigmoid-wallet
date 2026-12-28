import Base
import ./allowance.bend as A
import bend-mathlib@0.8.0.0/string.bend as S
import bend-mathlib@0.8.0.0/bool.bend as B
import ../evm/asset.bend as Asset

# An unpadded 19-byte owner shifts the spender into the first slot.
law question:
  for +owner: String
  for +spender: String
  for +a: {String.length(owner) == 40n : Nat}
  for b: {String.length(spender) == 40n : Nat}
  {String.take(A.calldata(owner,spender),34n) == "0xdd62ed3e000000000000000000000000" : String} &
  {String.drop(A.calldata(owner,spender),74n) == "000000000000000000000000" ++ spender : String} &
  {String.length(A.calldata(owner,spender)) == 138n : Nat} &
  {String.take(String.drop(A.calldata(owner,spender),34n),40n) == owner : String} &
  {String.drop(String.drop(A.calldata(owner,spender),74n),24n) == spender : String}

def first(+x: String, +y: String) -> {String.take(x ++ y,String.length(x)) == x : String}:
  match x:
    case SNil{}:
      match y:
        case SNil{}: {==}
        case SCon{_,_}: {==}
    case SCon{+h,+t}: Equal.cong(String,String,z => SCon{h,z},String.take(t ++ y,String.length(t)),t,first(t,y))

def last(+x: String, +y: String) -> {String.drop(x ++ y,String.length(x)) == y : String}:
  match x:
    case SNil{}:
      match y:
        case SNil{}: {==}
        case SCon{_,_}: {==}
    case SCon{_,t}: last(t,y)

def len(+x: String, +y: String) -> {String.length(x ++ y) == Nat.add(String.length(x),String.length(y)) : Nat}:
  match x:
    case SNil{}:
      match y:
        case SNil{}: {==}
        case SCon{_,_}: {==}
    case SCon{_,+t}: Equal.cong(Nat,Nat,z => 1n+z,String.length(t ++ y),Nat.add(String.length(t),String.length(y)),len(t,y))

def drop_zero(+x: String) -> {x == String.drop(x,0n) : String}:
  match x:
    case SNil{}: {==}
    case SCon{_,_}: {==}

def question(owner,spender,a,b):
  +tail = "000000000000000000000000" ++ spender
  (first("0xdd62ed3e000000000000000000000000",owner ++ tail),
   (%a : {String.drop(owner ++ tail,_) == tail : String}; last(owner,tail)),
   Equal.cong(Nat,Nat,z => 34n+z,String.length(owner ++ tail),104n,(%b : {String.length(owner ++ tail) == 64n+_ : Nat};
    %a : {String.length(owner ++ tail) == Nat.add(_,String.length(tail)) : Nat}; len(owner,tail))),
   (%drop_zero(owner ++ tail) : {String.take(_,40n) == owner : String}; %a : {String.take(owner ++ tail,_) == owner : String}; first(owner,tail)),
   (%Equal.sym(String,spender,String.drop(spender,0n),drop_zero(spender)) : {String.drop(String.drop(owner ++ tail,40n),24n) == _ : String}; %a : {String.drop(String.drop(owner ++ tail,_),24n) == String.drop(spender,0n) : String};
    Equal.cong(String,String,z => String.drop(z,24n),String.drop(owner ++ tail,String.length(owner)),tail,last(owner,tail))))

law matching:
  for +x: A.Snapshot
  {A.current(x,x) == True{} : Bool}

def matching(x):
  match x:
    case A.At{Asset.Contract{+d,+g,+c},+o,+b}:
      +point = String.eq(o,o) && String.eq(b,b)
      %S.eq_refl_sym(d) : {Bool.and(Bool.and(_,String.eq(g,g) && String.eq(c,c)),point) == True{} : Bool}
      %S.eq_refl_sym(g) : {Bool.and(Bool.and(_,String.eq(c,c)),point) == True{} : Bool}
      %S.eq_refl_sym(c) : {Bool.and(_,point) == True{} : Bool}
      %S.eq_refl_sym(o) : {Bool.and(_,String.eq(b,b)) == True{} : Bool}
      S.eq_refl(b)
# A matching height or token ID alone misses reorgs and reused IDs.
law current_only:
  for +saved: A.Snapshot
  for +account: A.Snapshot
  for +h: {A.current(saved,account) == True{} : Bool}
  {saved == account : A.Snapshot}

def current_only(saved,account,h):
  match saved account:
    case A.At{Asset.Contract{+d,+g,+c},+o,+b} A.At{Asset.Contract{+e,+r,+k},+p,+t}:
      +asset = Asset.same(Asset.Contract{d,g,c},Asset.Contract{e,r,k})
      +rest = String.eq(o,p) && String.eq(b,t)
      +id = B.eq_true_of_and_left(asset,rest,h)
      +point = B.eq_true_of_and_right(asset,rest,h)
      +both = String.eq(g,r) && String.eq(c,k)
      +gc = B.eq_true_of_and_right(String.eq(d,e),both,id)
      %S.eq_of_eq_true(d,e,B.eq_true_of_and_left(String.eq(d,e),both,id)) : {A.At{Asset.Contract{d,g,c},o,b} == A.At{Asset.Contract{_,r,k},p,t} : A.Snapshot}
      %S.eq_of_eq_true(g,r,B.eq_true_of_and_left(String.eq(g,r),String.eq(c,k),gc)) : {A.At{Asset.Contract{d,g,c},o,b} == A.At{Asset.Contract{d,_,k},p,t} : A.Snapshot}
      %S.eq_of_eq_true(c,k,B.eq_true_of_and_right(String.eq(g,r),String.eq(c,k),gc)) : {A.At{Asset.Contract{d,g,c},o,b} == A.At{Asset.Contract{d,g,_},p,t} : A.Snapshot}
      %S.eq_of_eq_true(o,p,B.eq_true_of_and_left(String.eq(o,p),String.eq(b,t),point)) : {A.At{Asset.Contract{d,g,c},o,b} == A.At{Asset.Contract{d,g,c},_,t} : A.Snapshot}
      %S.eq_of_eq_true(b,t,B.eq_true_of_and_right(String.eq(o,p),String.eq(b,t),point)) : {A.At{Asset.Contract{d,g,c},o,b} == A.At{Asset.Contract{d,g,c},o,_} : A.Snapshot}
      {==}

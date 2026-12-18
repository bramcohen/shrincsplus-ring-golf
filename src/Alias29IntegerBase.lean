import Alias29CachedRows
namespace Alias29.Integer
open FastRows
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000
def W : Nat := 480
def B : Nat := 2^W
def S : Nat := 2^192
def all65 : Nat := B^65-1
def ones : Nat := all65/(B-1)
def mask : Nat := ones*(2^(W-192)-1)
def ceil (x y : Nat) := (x+(y-1))/y
def summ (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => summ f n + f n
def digits (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => digits f n + (f n <<< (W*n))
def padded (x : Nat) :=
  (x%B)*((B^6-1)/(B-1)) + (x <<< (6*W)) +
    (((x >>> (65*W))*((B^11-1)/(B-1))) <<< (72*W))
def rounded (x : Nat) := ((x+ones*(S-1)) >>> 192) &&& mask
def field (x j : Nat) := (x >>> (136*j)) % base
def grid (b s m k a c : Nat) :=
  (known.read ⟨false,b,s,if a+c=0 then 2 else m,k,a,c⟩).toNat
def marked (b s d k a c : Nat) :=
  (known.read ⟨true,b,s,d,k,a,c⟩).toNat
def row (b s m k a c i : Nat) :=
  digits (fun j => field (grid b s m k a c) (i*12+(11-j))) 12
def mass (b s k a c i : Nat) :=
  summ (fun j => field (grid b s 2 k a c) (i*12+j)) 12
def excess (b s k a c i : Nat) :=
  if i=0 ∨ a+c=0 then 0 else
  2048*(field (marked b s 1 k a c) i+field (marked b s 2 k a c) i+field (marked b s 3 k a c) i)
def full (s k a c : Nat) :=
  let R := 2^256
  let e := if s=0 then (122+6*R) else if s=1 then 60+4*R else 0
  let l := if s<3 then 104+24*R else if s=3 then 48+16*R else 0
  (15+R)^k*e^a*l^c
def scalar (b s k a c i : Nat) :=
  if k+a+c ≥ 7 then (full s k a c >>> (256*i)) % (2^256)
  else if k=0 then
    if a=0 ∨ s≠0 then 0 else field (marked b s 4 0 a c) i
  else mass b s k a c i + excess b s k a c i
def divisor (b k a c : Nat) :=
  let t := k+a+c
  if t ≥ 7 then 16^t else (16*radix b)^t * radix b * (if k=0 then 1 else 2048)
def denom : Nat := 1020^4*6120^3
def cellNum (k r : Nat) (sq : Bool) : Nat :=
  if k ≥ 4 then denom else
  match k,r with
  | 0,0 => 0
  | 0,1 => 0
  | 0,2 => 241045414878320640000
  | 0,3 => 4467332098042123392000
  | 1,0 => if sq then 1318662154598400000 else 553276972099584000000
  | 1,1 => if sq then 550516916640163968000 else 5507483984505838080000
  | 1,2 => 14855961840633958464000
  | 1,3 => 26989751848766845636800
  | 2,0 => if sq then 2127416882898806784000 else 18409980753113425920000
  | 2,1 => 31014143841011713920000
  | 2,2 => 44361040345197005001600
  | 2,3 => 57625375378621784282640
  | 3,0 => 49371769846965597696000
  | 3,1 => 61650291105948972153600
  | 3,2 => 73580554149550865958240
  | 3,3 => 84847606515483360614420
  | _,_ => denom
structure Five where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
def read (t : Five) : Nat → Nat
  | 0 => t.a
  | 1 => t.b
  | 2 => t.c
  | 3 => t.d
  | _ => t.e
def bump (a x y : Nat) := (2048-a)*x+a*y
def push (p : Nat) (t : Five) : Five :=
  ⟨bump p t.a t.b,bump p t.b t.c,bump p t.c t.d,bump p t.d t.e,bump p t.e t.e⟩
def batch (f : Nat → Nat) (l : List Nat) := l.foldr push ⟨f 0,f 1,f 2,f 3,f 4⟩
def tickets (l z h : Nat) := List.replicate l 6 ++ List.replicate (z-h) 24 ++ List.replicate h 48
def amount (k l z h : Nat) (sq : Bool) := (batch (fun i => cellNum k i sq) (tickets l z h)).a
def zm : Nat := 2^18*4992*2160-(36*614407+512*36*82+512*4992*6*2)
def top (u q : Nat) := 39*135*255^15*16773*4002*(if u=16 then 745 else if u=32 then 820 else 828)*q*16*25
def bot (u k : Nat) := 2^96*29*zm*u*78*max k 1
def point (k M D T N r : Nat) :=
  let m := M*N*2^r
  if r=0 ∨ k=0 then ceil (M*S) T
  else if 2*D ≤ m then ceil (D*S) (N*2^r*T)
  else ceil ((4*D-m)*M*S) (4*D*T)
def terminal (u q k l z h : Nat) :=
  digits (point k (amount k l z h false) (amount k l z h true * top u q * 2^16)
    (denom*2048^(l+z)) (bot u k)) 66
end Alias29.Integer

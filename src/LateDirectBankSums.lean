import LateDirectBankRows

/-! Numeric part of Gather, Joint and Ceiling for checking pooled columns
independently of the proof imports. -/
namespace Uniform2754.LateProduct.Fast.Bank.Sums
open Alias29 PairLite
set_option maxRecDepth 65000

def fused (d l h low high part : Nat) :=
  let fee := PairLite.fall d (l+h)
  if fee=0 then 0 else if part=0 then 0 else
    fee * (low+high)^(d-(l+h)) * part

def term (u b d : Nat) (v : Bool) (R : Nat) (m : PairLite.Mask) (x y z w : Nat) :=
  let s := starts u b
  let a := offer0 b v R x y z w
  let c := offer1 b v R x y z w
  let e := offer2 b v R x y z w
  let f := offer3 b v R x y z w
  let low := factorAt (decide (0<s)) a + factorAt (decide (1<s)) c
  let high := factorAt (decide (2<s)) e + factorAt (decide (3<s)) f
  let part := PairLite.reserve (m 0) (decide (0<s)) b a * (PairLite.reserve (m 1) (decide (1<s)) b c *
    (PairLite.reserve (m 2) (decide (2<s)) b e * PairLite.reserve (m 3) (decide (3<s)) b f))
  let h := roleCount m true
  let l := roleCount m false
  fused d l h low high part

def first (i a c r : Bool) : PairLite.Mask :=
  fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r

def pay (used : Bool) (g : Bool → Nat) :=
  if used then g false else 2*(g false+g true)

def eight (f : Bool → Bool → Bool → Nat) :=
  f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))

abbrev Quad := Nat × Nat × Nat × Nat × Nat

abbrev Grid := Nat → Nat → Nat → Nat → Int

abbrev SetUp := List Quad → List Quad

def scan (f : Nat → SetUp) : Nat → SetUp
  | 0 => fun s => s
  | j+1 => fun s => f j (scan f j s)

def store (b x y z w : Nat) (s : List Quad) :=
  let c := FastEnd.fastMass b x y z w
  if c=0 then s else (c,x,y,z,w)::s

def points (b : Nat) :=
  scan (fun x => scan (fun y => scan (fun z => scan (store b x y z) 10) 10) 10) 10 []

def wrap (F : Grid) : List Quad → Int
  | [] => 0
  | (c,x,y,z,w)::s => wrap F s + c * F x y z w

def payZ (y : Bool) (g : Bool → Int) :=
  if y then g false else 2*(g false+g true)

def geom (x m : Nat) :=
  if x=0 then 1 else if x=1 then m+1 else (x^(m+1)-1)/(x-1)

def seats (j : Bool) : Nat := if j then 2 else 0

def expand (i : Bool) (Z : Int) (A B C : Bool → Int) (F : Bool → Nat → Int) :=
  let n := seats i
  let v0 := payZ i (fun v => F v n)
  let v1 := F false (n+2)
  let v2 := F false (n+4)
  let v3 := F false (n+6)
  let p := B false * C false
  let q := B true * C false + B false * C true
  let r := B true * C true
  Z * (A false * (p*v0 + q*v1 + r*v2) + A true * (p*v1 + q*v2 + r*v3))

def remaining (d p j : Nat) :=
  let f := PairLite.fall d j
  if f=0 then 0 else f*p^(d-j)

def sumOffers (u b : Nat) (v : Bool) (R x y z w : Nat) :=
  let s := starts u b
  let low := factorAt (decide (0<s)) (offer0 b v R x y z w) +
    factorAt (decide (1<s)) (offer1 b v R x y z w)
  let high := factorAt (decide (2<s)) (offer2 b v R x y z w) +
    factorAt (decide (3<s)) (offer3 b v R x y z w)
  low + high

def axis (b : Nat) (u : Bool) (x : Nat) :=
  signAxis u (decide (x≤FastRows.cap b))

def fee (u b idx val : Nat) (j : Bool) := PairLite.reserve j (decide (idx<starts u b)) b val

def fastTariff (u b d R : Nat) (i o : Bool) (x y z w : Nat) :=
  let z₀ := axis b o w * fee u b 0 (offer0 b false R x y z w) i
  let A := fun a => axis b a x * fee u b 1 (offer1 b false R x y z w) a
  let B := fun c => axis b c y * fee u b 2 (offer2 b false R x y z w) c
  let C := fun r => axis b r z * fee u b 3 (offer3 b false R x y z w) r
  let F := fun v j => (remaining d (sumOffers u b v R x y z w) j : Int)
  if z₀=0 then 0 else expand i z₀ A B C F

def applyPrice (u b d R T L : Nat) (i o : Bool) (x y z w : Nat) :=
  let t := fastTariff u b d R i o x y z w
  if t=0 then 0 else t * geom (T*PairLite.center b R x y z w) L

def fast (u b d R T L : Nat) (i o : Bool) :=
  (wrap (applyPrice u b d R T L i o) (points b)).toNat

def ceiling (u b d L : Nat) (v : Bool) (m : PairLite.Mask) :=
  let t := FastRows.cap b + 1
  FastRows.radix b * term u b d v 1 m t t t t *
    geom (PairLite.center b 1 t t t t) L

def budget (u b d L : Nat) (i : Bool) :=
  eight (fun a c r =>
    pay (i || a || c || r) (fun v => ceiling u b d L v (first i a c r)))

def boundPair (u b N d : Nat) (i o : Bool) :=
  let R := budget u b d (N-d) i + 1
  (R,fast u b d R (R^(N+1)) (N-d) i o)

def read (N k s R Z : Nat) := ((Z / (R^(N+1))^k) % R^(N+1)) / R^s % R


def rate (f k d : Nat) (i o : Bool) (s : Nat) :=
  let p := boundPair (width f) (block f) 28 d i o
  read 28 k s p.1 p.2

def test (T : Table) (f d : Nat) (i o : Bool) :=
  every (fun k => check T (pool f k d i o) (rate f k d i o) (k+d+1)) (29-d)

end Uniform2754.LateProduct.Fast.Bank.Sums

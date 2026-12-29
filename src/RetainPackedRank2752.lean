import RetainPacked2752

/-! A single starting count does not require the remaining 28 coefficients
of the geometric series. Compute the projection at that count only. -/
namespace RetainPacked2752
open Alias29
set_option autoImplicit false
set_option exponentiation.threshold 65536

def directCode (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m d : PairLite.Mask) :=
  if PairLite.freeAt u b 0 n v R m = 0 then 0
  else (PairLite.calcSum u b k n v R m d).toNat

def takeTag (want tag x : Nat) := if want = tag then x else 0

def directQuote (u b k : Nat) (n : Bool → Nat) (R : Nat)
    (i seen a c r out : Bool) (tag : Nat) :=
  let m : PairLite.Mask := fun j =>
    if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r
  let d : PairLite.Mask := fun j =>
    if j.val=0 then a else if j.val=1 then c else if j.val=2 then r else out
  let g := fun v => directCode u b k n v R m d
  if seen || a || c || r || out then
    if i || a || c || r then
      takeTag 3 tag (2*g true) + takeTag 2 tag (g false-g true)
    else takeTag 0 tag (8*g true) + takeTag 1 tag (4*(g false-g true))
  else 0

def directMatrix (u b k e l : Nat) (i j h : Bool) (t : Fin 4) :=
  let f := fun a c r =>
    directQuote u b k (fun z => if z then l else e) (2^512) i j a c r h t.val
  f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))

def directLane (u b k e l : Nat) (i j h : Bool) (t : Fin 4) :=
  let a := kind u b
  widen (directMatrix (width a) (block a) k e l i j h t) (k+e+l+1)

end RetainPacked2752

import Uniform2754LateProductRateFold

/-! Split each sign axis at the top symbol. Sharing the two ranges avoids
recomputing every coordinate for each outgoing mask. -/
namespace Uniform2754.LateProduct.Fast.Box
open Alias29 PairLite

open Fold (R B geom)
def base (u b e : Nat) (v : Bool) (x y z w k : Nat) : Nat :=
  let s := starts u b
  let p := offer0 b v R x y z w
  let q := offer1 b v R x y z w
  let low := factorAt (decide (0<s)) p + factorAt (decide (1<s)) q
  low^k * geom (center b R x y z w) (28-e)

def point (u b e : Nat) (v i a : Bool) (z w x y : Nat) : Nat :=
  let mass := FastEnd.fastMass b x y z w
  if mass = 0 then 0 else
  let s := starts u b
  let p := offer0 b v R x y z w
  let q := offer1 b v R x y z w
  let f := reserve i (decide (0<s)) b p * reserve a (decide (1<s)) b q
  let g := base u b e v x y z w
  let val := if i then if a then g (e-4) else g (e-2) else if a then g (e-2) else g e
  mass * f * val

def side (b : Nat) (a : Bool) (f : Nat → Int) :=
  let n := FastRows.cap b + 1
  let lo := FastRows.total f n
  if a then lo else FastRows.total (fun x => f (n+x)) (10-n) - lo

def inner (u b e : Nat) (v i a c : Bool) (z w : Nat) : Int :=
  side b c (fun y => side b a (fun x => point u b e v i a z w x y))

def gather (u b e l : Nat) (v i j c r o : Bool) : Int :=
  let m : Mask := fun a => if a.val=0 then i else if a.val=1 then j else if a.val=2 then c else r
  let s := starts u b
  let f := fall l (roleCount m true) * fall e (roleCount m false)
  if f = 0 then 0 else
  (f:Int) * side b o (fun w => side b r (fun z =>
    let p := offer2 b v R 0 0 z w
    let q := offer3 b v R 0 0 z w
    let high := factorAt (decide (2<s)) p + factorAt (decide (3<s)) q
    let a := reserve (m 2) (decide (2<s)) b p * reserve (m 3) (decide (3<s)) b q
    if a = 0 then 0 else
    inner u b e v i j c z w * (a * high^(l-roleCount m true) : Nat)))

def quote (u b e l : Nat) (i a c r o : Bool) (tag : Nat) : Int :=
  let g := fun v => gather u b e l v i a c r o
  if i || a || c || r then (if tag=2 then g false else 0)
  else if tag=0 then 4*g true else if tag=1 then 2*(g false-g true) else 0

def eval (u b e l : Nat) (i o : Bool) (tag : Nat) : Nat :=
  let f := fun a c r => quote u b e l i a c r o tag
  let z := f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))
  (z % (B^(28-(e+l)+1):Nat)).toNat

end Uniform2754.LateProduct.Fast.Box

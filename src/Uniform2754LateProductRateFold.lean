import Uniform2754LateProductRaw

/-! Evaluate a column of matrix slabs at a common radix. The inner sum uses
the maximum degree for fixed e and can be shared by all l in the column. -/
namespace Uniform2754.LateProduct.Fast.Fold
open Alias29 PairLite

def R : Nat := 2^544
def B : Nat := R^29

def geom (p j : Nat) :=
  if p = 0 then 1 else ((p^(j+1) <<< (15776*(j+1))) - 1) / ((p <<< 15776) - 1)

def inner (u b e : Nat) (v : Bool) (m d : Mask) (z w : Nat) : Int :=
  let s := starts u b
  let n := e - roleCount m false
  FastRows.total (fun x => FastRows.total (fun y =>
    let mass := FastEnd.fastMass b x y z w
    if mass = 0 then 0 else
    let sign := calcOrient b d x y z w
    if sign = 0 then 0 else
    let p := offer0 b v R x y z w
    let q := offer1 b v R x y z w
    let low := factorAt (decide (0<s)) p + factorAt (decide (1<s)) q
    let a := reserve (m 0) (decide (0<s)) b p * reserve (m 1) (decide (1<s)) b q
    (mass:Int) * (sign * (a * low^n * geom (center b R x y z w) (28-e) : Nat))) 10) 10

def gather (u b e l : Nat) (v : Bool) (m d : Mask) : Int :=
  let s := starts u b
  let f := fall l (roleCount m true) * fall e (roleCount m false)
  if f = 0 then 0 else
  (f:Int) * FastRows.total (fun z => FastRows.total (fun w =>
    let p := offer2 b v R 0 0 z w
    let q := offer3 b v R 0 0 z w
    let high := factorAt (decide (2<s)) p + factorAt (decide (3<s)) q
    let a := reserve (m 2) (decide (2<s)) b p * reserve (m 3) (decide (3<s)) b q
    if a = 0 then 0 else
    inner u b e v m d z w * (a * high^(l-roleCount m true) : Nat)) 10) 10

def quote (u b e l : Nat) (i a c r o : Bool) (tag : Nat) : Int :=
  let m : Mask := fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r
  let d : Mask := fun j => if j.val=0 then a else if j.val=1 then c else if j.val=2 then r else o
  let g := fun v => gather u b e l v m d
  if i || a || c || r then (if tag=2 then g false else 0)
  else if tag=0 then 4*g true else if tag=1 then 2*(g false-g true) else 0

def eval (u b e l : Nat) (i o : Bool) (tag : Nat) : Nat :=
  let f := fun a c r => quote u b e l i a c r o tag
  let z := f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))
  (z % (B^(28-(e+l)+1):Nat)).toNat

end Uniform2754.LateProduct.Fast.Fold

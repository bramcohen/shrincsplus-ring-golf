import Uniform2754ChainRadiusProofJointFee22
import Lean.Elab.Term
import Lean.Meta.AppBuilder
namespace RadiusMini.Bias
set_option maxHeartbeats 150000000
set_option maxRecDepth 31000
set_option exponentiation.threshold 300000
open Alias29.FastRows Alias29.PairLite
def amounts (k e : Nat) (x : Bool) := if x then 14-k-e else e
def signed (a b c d : Bool) : Int :=
  if a then
    ([1000000,-885817,-751076,643710,-60850,-34833,-140342,230763] : List Int)[(if b then 1 else 0)+(if c then 2 else 0)+(if d then 4 else 0)]?.getD 0
  else 0
def orient (x y z w : Nat) := signed (decide (x≤8)) (decide (y≤8)) (decide (z≤8)) (decide (w≤8))
def atPower (k e : Nat) (v : Bool) (R : Nat) :=
  (totalCost 7 fun x y z w =>
    let a := orient x y z w
    if a=0 then 0 else a*calcTerm 16 7 k (amounts k e) v R (fun _ => false) x y z w).toNat
def one (k e : Nat) (v : Bool) :=
  let R := atPower k e v 1 + 1
  RadiusMini.Fee.unpeel R (atPower k e v R) 8
def pair (k e : Nat) := one k e false + one k e true

structure Factors where
  w : Int
  centered : Nat
  early : Nat
  late : Nat
  deriving Inhabited

def allFactors (v : Bool) : Array Factors := Id.run do
  let a := Alias29.FastEnd.projectAll 7
  let b := packed 7
  let count := fun x y z w : Nat =>
    if x*y*z*w = 0 then 0 else
    (b >>> (24*((x-1)+17*(y-1)+289*(z-1)+4913*(w-1)))) % (2^24)
  let X := 2^320
  let mut xs := #[]
  for j in [0:10000] do
      let x := j%10
      let y := j/10%10
      let z := j/100%10
      let w := j/1000
      let n := 9
      let c := (a >>> (16*j)) % 65536
      if c=0 || x=9 then continue
      let A := (if n≤x then 8*1445 else 0) + (if n≤y then 4*count x n n n else 0) +
        (if n≤z then 2*count x y n n else 0) + (if n≤w then count x y z n else 0) + count x y z w*X
      let B := (if n≤x then 16*1445 else 0) + (if v then 0 else 32*count x n n n) +
        (if n≤y then 8*1445 else 0) + (if n≤z then 4*count n y n n else 0) +
        (if n≤w then 2*count n y z n else 0) + 2*count n y z w*X
      let C := (if n≤y then 16*1445 else 0) + (if v then 0 else 32*count n y n n) +
        (if n≤z then 8*1445 else 0) + (if n≤w then 4*count n n z n else 0) + 4*count n n z w*X
      let D := (if n≤z then 16*1445 else 0) + (if v then 0 else 32*count n n z n) +
        (if n≤w then 8*1445 else 0) + 8*count n n n w*X
      let E := (if n≤w then 16*1445 else 0) + (if v then 0 else 32*count n n n w) + 16*1445*X
      xs := xs.push (⟨orient x y z w * (c:Int) * 16,A,B+C,D+E⟩ : Factors)
  return xs

def estimateAt (xs : Array Factors) (k e : Nat) : Nat := Id.run do
  let mut p : Int := 0
  for c in xs do
    let x := c.centered^k * c.early^e * c.late^(14-k-e)
    p := p + c.w*x
  return (p.toNat >>> 2560) % (2^320)

def guessed (k : Nat) : List Nat :=
  let xs := allFactors true
  let ys := allFactors false
  (List.range (15-k)).map fun e => estimateAt xs k e + estimateAt ys k e

elab "bias22Prices " k:num : term => do
  return ← Lean.Meta.mkListLit (Lean.mkConst `Nat) ((guessed k.getNat).map Lean.mkNatLit)
end RadiusMini.Bias

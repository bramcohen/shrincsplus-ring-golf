import LateDirectRoundRun
import LateDirectRangeRun

namespace Uniform2754.LateProduct.Fast.Bank.Run

inductive Pass (f : Nat → Nat → Bool) : Nat → Prop where
  | first : Pass f 0
  | add {a z : Nat} : Pass f a → f a z = true → Pass f z

def checks (D : Charges) (K : Directory) (M : Map) (n : Nat)
    (F : Bool → State → Nat) (a z : Nat) :=
  every (fun j =>
    let p := a+j
    let w := (Charges.row K M n p).2
    let ok := fun i => compare (D.detail n p i) (fun v => decide (F i w ≤ v))
    ok false && ok true) (z-a)

def pooled (D : Charges) (n : Nat) (F : Bool → Nat → Nat → Nat) (a z : Nat) :=
  every (fun j =>
    let k := a+j
    every (fun r =>
      decide (F false k r ≤ D.base n false k r) &&
      decide (F true k r ≤ D.base n true k r)) (n+1-k)) (z-a)

def testOther (T : Ends) (P : Prices) (A : Charges) (b n : Nat) :=
  pooled A n (fun i k r => Ends.sum4 (T.other P.pool b n i k r))

def testKept (T : Ends) (P : Prices) (A : Charges) (K : Directory) (M : Map) (b n : Nat) :=
  checks A K M n (fun i w => Ends.sum4 (T.kept P b n i w))

structure PagePass (T : Tape) (P : Prices) (u b n : Nat) : Prop where
  rows : Pass (T.range P u b n) 8192
  pool : T.pooled P u b n = true

end Uniform2754.LateProduct.Fast.Bank.Run

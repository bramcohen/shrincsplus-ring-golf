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

theorem Pass.s1 {f : Nat → Nat → Bool} {a : Nat} (z : Nat) (p : Pass f a)
    (h : f a z = true := by decide +kernel) : Pass f z := .add p h

theorem Pass.s2 {f : Nat → Nat → Bool} {a : Nat} (d : Nat) (p : Pass f a)
    (h1 : f a (a + d) = true := by decide +kernel)
    (h2 : f (a + d) (a + 2 * d) = true := by decide +kernel) : Pass f (a + 2 * d) :=
  .add (.add p h1) h2

theorem Pass.s4 {f : Nat → Nat → Bool} {a : Nat} (d : Nat) (p : Pass f a)
    (h1 : f a (a + d) = true := by decide +kernel)
    (h2 : f (a + d) (a + 2 * d) = true := by decide +kernel)
    (h3 : f (a + 2 * d) (a + 3 * d) = true := by decide +kernel)
    (h4 : f (a + 3 * d) (a + 4 * d) = true := by decide +kernel) : Pass f (a + 4 * d) :=
  .add (.add (.add (.add p h1) h2) h3) h4

theorem Pass.s8 {f : Nat → Nat → Bool} {a : Nat} (d : Nat) (p : Pass f a)
    (h1 : f a (a + d) = true := by decide +kernel)
    (h2 : f (a + d) (a + 2 * d) = true := by decide +kernel)
    (h3 : f (a + 2 * d) (a + 3 * d) = true := by decide +kernel)
    (h4 : f (a + 3 * d) (a + 4 * d) = true := by decide +kernel)
    (h5 : f (a + 4 * d) (a + 5 * d) = true := by decide +kernel)
    (h6 : f (a + 5 * d) (a + 6 * d) = true := by decide +kernel)
    (h7 : f (a + 6 * d) (a + 7 * d) = true := by decide +kernel)
    (h8 : f (a + 7 * d) (a + 8 * d) = true := by decide +kernel) : Pass f (a + 8 * d) :=
  .add (.add (.add (.add (.add (.add (.add (.add p h1) h2) h3) h4) h5) h6) h7) h8

theorem Pass.s16 {f : Nat → Nat → Bool} {a : Nat} (d : Nat) (p : Pass f a)
    (h1 : f a (a + d) = true := by decide +kernel)
    (h2 : f (a + d) (a + 2 * d) = true := by decide +kernel)
    (h3 : f (a + 2 * d) (a + 3 * d) = true := by decide +kernel)
    (h4 : f (a + 3 * d) (a + 4 * d) = true := by decide +kernel)
    (h5 : f (a + 4 * d) (a + 5 * d) = true := by decide +kernel)
    (h6 : f (a + 5 * d) (a + 6 * d) = true := by decide +kernel)
    (h7 : f (a + 6 * d) (a + 7 * d) = true := by decide +kernel)
    (h8 : f (a + 7 * d) (a + 8 * d) = true := by decide +kernel)
    (h9 : f (a + 8 * d) (a + 9 * d) = true := by decide +kernel)
    (h10 : f (a + 9 * d) (a + 10 * d) = true := by decide +kernel)
    (h11 : f (a + 10 * d) (a + 11 * d) = true := by decide +kernel)
    (h12 : f (a + 11 * d) (a + 12 * d) = true := by decide +kernel)
    (h13 : f (a + 12 * d) (a + 13 * d) = true := by decide +kernel)
    (h14 : f (a + 13 * d) (a + 14 * d) = true := by decide +kernel)
    (h15 : f (a + 14 * d) (a + 15 * d) = true := by decide +kernel)
    (h16 : f (a + 15 * d) (a + 16 * d) = true := by decide +kernel) : Pass f (a + 16 * d) :=
  .add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.add (.add (.add (.add (.add (.add p h1) h2) h3) h4) h5) h6) h7) h8)
    h9) h10) h11) h12) h13) h14) h15) h16

theorem PagePass.mkD {T P u b n} (rows : Pass (T.range P u b n) 8192)
    (pool : T.pooled P u b n = true := by decide +kernel) : PagePass T P u b n :=
  ⟨rows, pool⟩

end Uniform2754.LateProduct.Fast.Bank.Run

import SourceBlockDigit2752
import SourceRowContent2752

/-! SourceLean2752.md, Dynamic bit positions for individual blocks. -/
namespace RetainPacked2752.Pool
open RetainBatch2752 Content
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
  (packed_digit)
set_option autoImplicit false
set_option maxHeartbeats 1800000

def shifted (u b q : Nat) (w : State) : Vec :=
  let d := (blockMass w u b q 1 1).log2 + 1
  let R := 2^d
  let A := blockMass w u b q R (R^(q+1))
  fun r => read d r A

theorem shifted_eq (u b q : Nat) (w : State) :
    shifted u b q w = incoming u b q w := by
  funext r
  let d := (blockMass w u b q 1 1).log2 + 1
  have h : (block w u b q).eval 1 < 2^d := by
    rw [block_eval, one_pow]
    exact Nat.lt_log2_self
  have e := packed_digit r _ _ h
  rw [block_eval, block_coeff, ← pow_mul (2 : Nat) d r, ← Nat.shiftRight_eq_div_pow] at e
  exact e

def good (u b q : Nat) (x : Output) : Batch Column :=
  if inRange q x then columns q x.2 x.1 true (shifted u b q x.2) else []

theorem good_eq (u b q : Nat) : good u b q = regularGood u b q := by
  funext x
  simp only [good, shifted_eq, regularGood, regularColumns]

def mergeShift (u b q : Nat) (xs : Batch Output) (ys : Batch Entry) :=
  bundle rowIndex 26 (emitContent u b q)
    (expand (good u b q) xs ++ expand (freshColumns q) ys) ++
    expand (regularRest u b q) xs

def runShift (s : Config) : Nat → Batch Output
  | 0 => []
  | b+1 => if b = 0 then [] else
    radix stateIndex 27 (mergeShift s.u b s.q (runShift s b)
      (scale (Products.multiplier s.u s.q b) (youngList s.u b s.q (mass s (b-1)))))

theorem runShift_eq (s : Config) (b : Nat) : runShift s b = runContent s b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [runShift, runContent, ih]
    simp only [mergeShift, mergedContent, good_eq]

#print axioms shifted_eq
#print axioms good_eq
#print axioms runShift_eq
end RetainPacked2752.Pool

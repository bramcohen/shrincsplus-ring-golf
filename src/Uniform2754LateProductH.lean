import Uniform2754ChainPrefixProofHeadSkip
import Uniform2754ChainPrefixProofDoubleFull

/-! Raw terminal coefficients for the late product recurrence. -/
namespace Uniform2754.LateProduct

open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

private def digits (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => digits f n + f n

private theorem digits_eq (f : ℕ → ℕ) (n : ℕ) :
    digits f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [digits]
  | succ n ih => rw [digits, ih, sum_range_succ]

/-- Sum the packed terminal rates, subtracting the negative part per digit. -/
def H (c k e l : ℕ) (i o : Bool) : ℕ :=
  if l = 0 then
    if c = 0 then
      if i = o then digits (headRate k e i) 29 else 0
    else digits (fun s => secondRate k false e i o s - secondRate k true e i o s) 29
  else 0

theorem H_zero {c k e l : ℕ} {i o : Bool} (hl : 0 < l) :
    H c k e l i o = 0 := by
  rw [H, if_neg (Nat.ne_of_gt hl)]

theorem H_eq {c k e l : ℕ} (i o : Bool) (hc : c < 2) (h : k+e+l ≤ 28) :
    H c k e l i o = ∑ s : Fin 29, library 28 8 c k i e l o s := by
  interval_cases c
  · simp_rw [priceAtHead k (by decide : 8 ≤ (8 : Fin 11).val) e l h i o]
    by_cases hl : l = 0 <;> by_cases hi : i = o <;>
      simp [H, hl, hi, digits_eq, Fin.sum_univ_eq_sum_range]
  · simp_rw [priceAtSecond k e l i o (by decide : 8 ≤ (8 : Fin 11).val) h]
    by_cases hl : l = 0
    · simp only [H, hl, if_true, one_ne_zero, if_false, digits_eq]
      exact (Fin.sum_univ_eq_sum_range
        (fun s => secondRate k false e i o s - secondRate k true e i o s) 29).symm
    · simp [H, hl]

#print axioms H_eq
#print axioms H_zero
end Uniform2754.LateProduct

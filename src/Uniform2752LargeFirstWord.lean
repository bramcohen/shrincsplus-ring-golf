import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset
noncomputable section

inductive Change where
  | normal
  | free (slot : ℕ)
  | forced (slot : ℕ)
  deriving DecidableEq

/-- Read d oriented bits after the First slot, then a fresh exit bit.
At a near endpoint of age z the count d is z+1. -/
def readWord : (d : ℕ) → ℕ → (Fin (d+1) → Bool) → Change
  | 0, j, w => if w 0 then .forced j else .normal
  | d+1, j, w => if w 0 then .free (j+1) else readWord d (j+1) (fun i => w i.succ)

def quote (p : Change → ℚ) : ℕ → ℕ → ℚ
  | 0, j => (p (.forced j) + p .normal) / 2
  | d+1, j => (p (.free (j+1)) + quote p d (j+1)) / 2

theorem word_sum (p : Change → ℚ) (d j : ℕ) :
    (∑ w, p (readWord d j w)) = 2^(d+1) * quote p d j := by
  induction d generalizing j with
  | zero =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (0+1) => Bool))
      (fun w => p (readWord 0 j w)),Fintype.sum_prod_type,Fintype.sum_bool]
    simp [Fin.consEquiv_apply,readWord,quote]
    ring
  | succ d ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1+1) => Bool))
      (fun w => p (readWord (d+1) j w)),Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [Fin.consEquiv_apply,readWord,Fin.cons_zero,Fin.cons_succ,if_true,
      Bool.false_eq_true,if_false,quote,sum_const,card_univ,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul, Nat.cast_pow,Nat.cast_ofNat]
    rw [ih (j+1)]
    ring

theorem quote_eq (p : Change → ℚ) (d j : ℕ) :
    quote p d j =
      (∑ i ∈ range d, p (.free (j+i+1)) / 2^(i+1)) +
      (p (.forced (j+d)) + p .normal) / 2^(d+1) := by
  induction d generalizing j with
  | zero => simp [quote]
  | succ d ih =>
    rw [quote,ih,sum_range_succ']
    have hs : (∑ i ∈ range d, p (.free (j+(i+1)+1)) / 2^(i+1+1)) =
        (∑ i ∈ range d, p (.free (j+1+i+1)) / 2^(i+1)) / 2 := by
      rw [sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [show j+(i+1) = j+1+i by omega,pow_succ _ (i+1),div_div]
    rw [hs,show j+(d+1) = j+1+d by omega,pow_succ _ (d+1)]
    ring

theorem quote_one (d j : ℕ) : quote (fun _ => 1) d j = 1 := by
  induction d generalizing j with
  | zero => norm_num [quote]
  | succ d ih => rw [quote,ih]; norm_num

theorem quote_mono {p q : Change → ℚ} (h : ∀ x, p x ≤ q x) (d j : ℕ) :
    quote p d j ≤ quote q d j := by
  induction d generalizing j with
  | zero => exact div_le_div_of_nonneg_right (add_le_add (h _) (h _)) (by norm_num)
  | succ d ih => exact div_le_div_of_nonneg_right (add_le_add (h _) (ih _)) (by norm_num)

theorem word_average (p : Change → ℚ) (d j : ℕ) :
    (∑ w, p (readWord d j w)) / (Fintype.card (Fin (d+1) → Bool) : ℚ) = quote p d j := by
  rw [word_sum,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  push_cast
  exact mul_div_cancel_left₀ _ (by positivity)

#print axioms word_average
#print axioms quote_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover

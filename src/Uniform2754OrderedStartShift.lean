import Uniform2754OrderedStartPivot
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

namespace Uniform2754.OrderedStart.Pivot
open Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option Elab.async false

def base (D : ℕ) : ℚ := 1 / 2 ^ min D 11

def excess (D l : ℕ) : ℚ := 2 ^ (min D 11 + l - D) - 1

theorem baseNN (D : ℕ) : 0 ≤ base D := by unfold base; positivity

theorem excessNN (D l : ℕ) : 0 ≤ excess D l :=
  sub_nonneg.mpr (one_le_pow₀ (by decide : (1:ℚ) ≤ 2))

theorem cap (D l : ℕ) (hl : l ≤ D) :
    base D * (1 + excess D l) = base (D-l) := by
  unfold base excess
  rw [add_sub_cancel,one_div,one_div,←div_eq_inv_mul,div_eq_iff (by positivity),
    ←div_eq_inv_mul,eq_div_iff (by positivity),←pow_add,
    show min D 11 + l - D + min (D-l) 11 = min D 11 by omega]

/-- Shift each owner's site by the prescribed offset from the target.
The last marked depth controls the time available to mix. -/
theorem shifted {I Z : Type} [DecidableEq I] [Fintype Z]
    (S : Finset I) (D : ℕ) (last : I → ℕ) (hl : ∀ i ∈ S, last i ≤ D)
    (t : Z → ℚ) (w : I → Z → ℚ) (σ : I → Z ≃ Z)
    (tc : ∀ z, t z ≤ base D) (tm : ∑ z, t z ≤ 1)
    (wn : ∀ i ∈ S, ∀ z, 0 ≤ w i z)
    (wc : ∀ i ∈ S, ∀ z, w i z ≤ base (D-last i))
    (wm : ∀ i ∈ S, ∑ z, w i z ≤ 1) :
    ∑ z, t z * ∏ i ∈ S, w i (σ i z) ≤
      base D ^ S.card * factor (fun i => excess D (last i)) S := by
  refine relative univ (baseNN D) (fun i _ => excessNN D (last i)) t
    (fun i z => w i (σ i z)) (fun z _ => tc z) tm
    (fun i hi z _ => wn i hi _) ?_ ?_
  · intro i hi z _
    rw [cap _ _ (hl i hi)]
    exact wc i hi _
  intro i hi
  rw [Equiv.sum_comp (σ i) (w i)]
  exact wm i hi

#print axioms shifted
end
end Uniform2754.OrderedStart.Pivot

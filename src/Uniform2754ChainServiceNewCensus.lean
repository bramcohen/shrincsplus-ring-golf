import Uniform2754CallsCensus
import Uniform2754ChainServiceNewRerun

namespace Uniform2754.Calls.Digest.Plan
open Alias29.U2754.Digest (Answer)
open Retry (Frame Attempt)
open Uniform2753.Service.Tariff (Uq z reused)
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option Elab.async false

abbrev charge53 (w : Width) (u : ℚ) := z w.row * Uniform2753.Service.Tariff.fresh u
variable {H Ω : Type} [Fintype Ω] [Nonempty Ω] (p : Plan H Ω)

structure Budget53 (u : ℚ) : Prop where
  fresh : ∀ a w, mode p.mark p.past a = .fresh w → p.cost u a ≤ (charge53 w u : ℝ)
  old : ∀ a, mode p.mark p.past a = .old → p.cost u a ≤ ((z 15 * reused u : ℚ) : ℝ)

omit [Nonempty Ω] in
private theorem avg53 (u : ℚ) (kind : Mode) (g : Frame H → ℝ) (b : ℝ)
    (law : ∀ a x, g (p.frame (a,x)) =
      if mode p.mark p.past a = kind then (p.play a x).pay (fun _ => u) else 0)
    (h : ∀ a, mode p.mark p.past a = kind → p.cost u a ≤ b) :
    (𝔼 a, g (p.frame a)) ≤ pr (fun a => mode p.mark p.past a = kind) * b := by
  rw [ex_prod,pr,expect_mul]
  refine expect_le_expect fun a _ => ?_
  by_cases e : mode p.mark p.past a = kind
  · simpa only [law,if_pos e,one_mul,cost] using h a e
  · simp [law,e]

private theorem signs53 (j : ℕ) (hj : j < 26) :
    (∀ w, 0 ≤ charge53 w (Uq (j+1))) ∧ 0 ≤ z 15 * reused (Uq (j+1)) := by
  constructor
  · intro w
    cases w <;> revert j <;> decide +kernel
  · revert j
    decide +kernel

theorem law53 {j : ℕ} (hj : j < 26) (len : p.past.length = j)
    (h : p.Budget53 (Uq (j+1))) : Uniform2753.Service.Tariff.Law p.frame j := by
  subst j
  constructor
  · rw [skip_eq]
    exact skipped p.mark p.past
  · intro w
    refine (p.avg53 (Uq (p.past.length+1)) (.fresh w)
      (fun y => y.newCost w (Uq (p.past.length+1))) _ ?_ (fun a => h.fresh a w)).trans ?_
    · intro a x
      cases e : mode p.mark p.past a <;> simp [frame,e,Frame.newCost]
    · rw [Uniform2753.Service.Tariff.newBill,mul_assoc _ (z w.row),
        Rat.cast_mul (Signing.acceptance * Signing.wt (Retry.widthIndex w)) _]
      exact mul_le_mul_of_nonneg_right (fresh p.mark p.past w)
        (Rat.cast_nonneg.mpr ((signs53 _ hj).1 w))
  · refine (p.avg53 (Uq (p.past.length+1)) .old
      (fun y => y.oldCost (Uq (p.past.length+1))) _ ?_ h.old).trans ?_
    · intro a x
      cases e : mode p.mark p.past a <;> simp [frame,e,Frame.oldCost]
    · conv_rhs => rw [Uniform2753.Service.Tariff.oldBill,Rat.cast_mul]
      exact mul_le_mul_of_nonneg_right (old p.mark p.past)
        (Rat.cast_nonneg.mpr (signs53 _ hj).2)

#print axioms law53
end
end Uniform2754.Calls.Digest.Plan

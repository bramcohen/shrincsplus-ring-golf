import SignLogCapMomentSharedSheet2752
import SignLogCapMomentStages2752

/-! Conditional Owner stage prices on the canonical shared tail.
See docs/reduction/CanonicalSharedOwnerFiberPrice2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest
open Uniform2754.Calls.Retry (widthIndex)
open Uniform2752.SignSheet15 (widthBlocks priceQ stageBadQ stageFailQ)
open Uniform2754.Calls (Width)
open Finset
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

/-- The physical charge, ordinary moment and defect inputs on one width fiber. -/
def SharedOwnerFiberInputs {X : Type} [Fintype X]
    (w : Width) (E pass : X → Prop) (cost : X → ℕ) : Prop :=
  ∃ Good : X → Prop,
    (∀ g, E g → cost g ≤ widthBlocks (widthIndex w) + 1250000) ∧
    ((𝔼 g, if E g ∧ pass g ∧ Good g then blockRate BUDGET_SIGN ^ cost g else 0) ≤
      (zWidth w * ((Uniform2752.CountScreen.data 0).multiplier : ℝ) / 10^10) *
        (𝔼 g, if E g then (1 : ℝ) else 0)) ∧
    ((𝔼 g, if E g ∧ pass g ∧ ¬ Good g then (1 : ℝ) else 0) ≤
      (stageBadQ 0 : ℝ) * (𝔼 g, if E g then (1 : ℝ) else 0)) ∧
    ((𝔼 g, if E g ∧ ¬ pass g then (1 : ℝ) else 0) ≤
      (stageFailQ 0 : ℝ) * (𝔼 g, if E g then (1 : ℝ) else 0))

theorem shared_owner_price_at_width {X : Type} [Fintype X] (w : Width)
    (E pass : X → Prop) (cost : X → ℕ) (input : SharedOwnerFiberInputs w E pass cost) :
    ((𝔼 g, if E g ∧ pass g then blockRate BUDGET_SIGN ^ cost g else 0) ≤
      zWidth w * (ownerCoeffA0Q : ℝ) * (𝔼 g, if E g then (1 : ℝ) else 0)) ∧
    ((𝔼 g, if E g ∧ ¬ pass g then blockRate BUDGET_SIGN ^ cost g else 0) ≤
      zWidth w * (ownerCoeffF0Q : ℝ) * (𝔼 g, if E g then (1 : ℝ) else 0)) := by
  obtain ⟨Good,hard,ordinary,bad,fail⟩ := input
  let B := zWidth w * (priceQ 1250000 : ℝ)
  let A := zWidth w * ((Uniform2752.CountScreen.data 0).multiplier : ℝ) / 10^10
  have positive : 0 ≤ B := (pow_nonneg (zero_le_one.trans (blockRate_one _)) _).trans (owner_hard_pow_le w)
  have major (g : X) (mem : E g) : blockRate BUDGET_SIGN ^ cost g ≤ B :=
    (pow_le_pow_right₀ (blockRate_one _) (hard g mem)).trans (owner_hard_pow_le w)
  have passCoeff : A + B * (stageBadQ 0 : ℝ) = zWidth w * (ownerCoeffA0Q : ℝ) := by
    unfold A B ownerCoeffA0Q
    push_cast
    ring
  have failCoeff : B * (stageFailQ 0 : ℝ) = zWidth w * (ownerCoeffF0Q : ℝ) := by
    unfold B ownerCoeffF0Q
    push_cast
    ring
  have passValue (g : X) :
      (if E g then blockRate BUDGET_SIGN ^ cost g * (if pass g then (1 : ℝ) else 0) else 0) =
      (if E g ∧ pass g then blockRate BUDGET_SIGN ^ cost g else 0) := by
    by_cases he : E g <;> by_cases hp : pass g <;> simp [he,hp]
  have failValue (g : X) :
      (if E g then blockRate BUDGET_SIGN ^ cost g * (if pass g then (0 : ℝ) else 1) else 0) =
      (if E g ∧ ¬ pass g then blockRate BUDGET_SIGN ^ cost g else 0) := by
    by_cases he : E g <;> by_cases hp : pass g <;> simp [he,hp]
  constructor
  · simpa only [passValue,mul_one,mul_zero,add_zero,passCoeff] using
      stage_succ_fail_split E pass Good cost 1 0 A B (stageBadQ 0 : ℝ) (stageFailQ 0 : ℝ)
        zero_le_one le_rfl positive ordinary major bad fail
  · simpa only [failValue,mul_one,mul_zero,zero_add,failCoeff] using
      stage_succ_fail_split E pass Good cost 0 1 A B (stageBadQ 0 : ℝ) (stageFailQ 0 : ℝ)
        le_rfl zero_le_one positive ordinary major bad fail

/-- Width can vary within the observation fiber. Its pointwise cap is enough
to sum the exact width-conditioned estimates. -/
theorem shared_owner_fiber_prices {X : Type} [Fintype X]
    (s : Fin 3) (width : X → Width) (E pass : X → Prop) (cost : X → ℕ)
    (input : ∀ w, SharedOwnerFiberInputs w (fun g => E g ∧ width g = w) pass cost) :
    ((𝔼 g, if E g ∧ pass g then blockRate BUDGET_SIGN ^ cost g else 0) ≤
      sharedBackA s s.val * (𝔼 g, if E g then (1 : ℝ) else 0)) ∧
    ((𝔼 g, if E g ∧ ¬ pass g then blockRate BUDGET_SIGN ^ cost g else 0) ≤
      sharedBackF s s.val * (𝔼 g, if E g then (1 : ℝ) else 0)) := by
  letI : Fintype Width := instFintypeWidth
  have aggregate (P : X → Prop) (M : ℝ)
      (localBound : ∀ w,
        (𝔼 g, if (E g ∧ width g = w) ∧ P g then blockRate BUDGET_SIGN ^ cost g else 0) ≤
          M * 𝔼 g, if E g ∧ width g = w then (1 : ℝ) else 0) :
      (𝔼 g, if E g ∧ P g then blockRate BUDGET_SIGN ^ cost g else 0) ≤
        M * (𝔼 g, if E g then (1 : ℝ) else 0) := by
    rw [mul_comm M]
    apply expect_le_of_fibers width
    intro w
    have charge :
        (𝔼 g, if width g = w then
          (if E g ∧ P g then blockRate BUDGET_SIGN ^ cost g else 0) else 0) =
        (𝔼 g, if (E g ∧ width g = w) ∧ P g then blockRate BUDGET_SIGN ^ cost g else 0) := by
      refine Finset.expect_congr rfl fun g _ => ?_
      by_cases eq : width g = w <;> simp [eq]
    have mass :
        (𝔼 g, if width g = w then (if E g then (1 : ℝ) else 0) else 0) =
        (𝔼 g, if E g ∧ width g = w then (1 : ℝ) else 0) := by
      refine Finset.expect_congr rfl fun g _ => ?_
      by_cases eq : width g = w <;> simp [eq]
    rw [charge,mass,mul_comm _ M]
    exact localBound w
  have passNonneg : (0 : ℝ) ≤ (ownerCoeffA0Q : ℝ) := by
    exact_mod_cast (show (0 : ℚ) ≤ ownerCoeffA0Q by decide +kernel)
  have failNonneg : (0 : ℝ) ≤ (ownerCoeffF0Q : ℝ) := by
    exact_mod_cast (show (0 : ℚ) ≤ ownerCoeffF0Q by decide +kernel)
  have massNonneg (w : Width) : 0 ≤ 𝔼 g, if E g ∧ width g = w then (1 : ℝ) else 0 :=
    Finset.expect_nonneg fun g _ => by split_ifs <;> norm_num
  constructor
  · rw [sharedBackA,if_neg (Nat.lt_irrefl _)]
    apply aggregate
    intro w
    exact (shared_owner_price_at_width w _ pass cost (input w)).1.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (zWidth_le_sharedWidthCap w) passNonneg)
        (massNonneg w))
  · rw [sharedBackF,if_neg (Nat.lt_irrefl _)]
    apply aggregate
    intro w
    exact (shared_owner_price_at_width w _ pass cost (input w)).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (zWidth_le_sharedWidthCap w) failNonneg)
        (massNonneg w))

#print axioms shared_owner_fiber_prices
end
end Alias29.U2752.LogCap.Price

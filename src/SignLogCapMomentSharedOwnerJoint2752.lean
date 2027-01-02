import SignLogCapMomentSharedSheet2752
import SignLogCapMomentCoupling2752

/-! Keep the auxiliary Owner table in the conditional reached-fiber price.
See docs/reduction/SharedOwnerJointFiber2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest
open Uniform2754.Calls.Retry (widthIndex)
open Uniform2752.SignSheet15 (widthBlocks priceQ stageBadQ stageFailQ)
open Uniform2754.Calls (Width)
open Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

/-- Inputs on one physical Owner width fiber, retaining the independent ideal table. -/
def SharedOwnerJointFiberInputs {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (w : Width) (E pass : X → Prop) (cost : X → ℕ) : Prop :=
  ∃ Good : X × Y → Prop,
    (∀ x, E x → cost x ≤ widthBlocks (widthIndex w) + 1250000) ∧
    ((𝔼 p : X × Y, if E p.1 ∧ pass p.1 ∧ Good p then
        blockRate BUDGET_SIGN ^ cost p.1 else 0) ≤
      (zWidth w * ((Uniform2752.CountScreen.data 0).multiplier : ℝ) / 10^10) *
        (𝔼 x : X, if E x then (1 : ℝ) else 0)) ∧
    ((𝔼 p : X × Y, if E p.1 ∧ pass p.1 ∧ ¬ Good p then (1 : ℝ) else 0) ≤
      (stageBadQ 0 : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0)) ∧
    ((𝔼 p : X × Y, if E p.1 ∧ ¬ pass p.1 then (1 : ℝ) else 0) ≤
      (stageFailQ 0 : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0))

/-- The joint ordinary and defect inputs imply the exact physical Owner coefficients. -/
theorem shared_owner_joint_price_at_width {X Y : Type}
    [Fintype X] [Fintype Y] [Nonempty Y] (w : Width)
    (E pass : X → Prop) (cost : X → ℕ)
    (input : SharedOwnerJointFiberInputs w E pass cost (Y := Y)) :
    ((𝔼 x : X, if E x ∧ pass x then blockRate BUDGET_SIGN ^ cost x else 0) ≤
      zWidth w * (ownerCoeffA0Q : ℝ) *
        (𝔼 x : X, if E x then (1 : ℝ) else 0)) ∧
    ((𝔼 x : X, if E x ∧ ¬ pass x then blockRate BUDGET_SIGN ^ cost x else 0) ≤
      zWidth w * (ownerCoeffF0Q : ℝ) *
        (𝔼 x : X, if E x then (1 : ℝ) else 0)) := by
  obtain ⟨Good, hard, ordinary, bad, fail⟩ := input
  let B := zWidth w * (priceQ 1250000 : ℝ)
  let A := zWidth w * ((Uniform2752.CountScreen.data 0).multiplier : ℝ) / 10^10
  have positive : 0 ≤ B :=
    (pow_nonneg (zero_le_one.trans (blockRate_one _)) _).trans (owner_hard_pow_le w)
  have major (x : X) (mem : E x) : blockRate BUDGET_SIGN ^ cost x ≤ B :=
    (pow_le_pow_right₀ (blockRate_one _) (hard x mem)).trans (owner_hard_pow_le w)
  have passCoeff : A + B * (stageBadQ 0 : ℝ) = zWidth w * (ownerCoeffA0Q : ℝ) := by
    unfold A B ownerCoeffA0Q
    push_cast
    ring
  have failCoeff : B * (stageFailQ 0 : ℝ) = zWidth w * (ownerCoeffF0Q : ℝ) := by
    unfold B ownerCoeffF0Q
    push_cast
    ring
  have passValue (x : X) :
      (if E x then blockRate BUDGET_SIGN ^ cost x * (if pass x then (1 : ℝ) else 0) else 0) =
      (if E x ∧ pass x then blockRate BUDGET_SIGN ^ cost x else 0) := by
    by_cases he : E x <;> by_cases hp : pass x <;> simp [he, hp]
  have failValue (x : X) :
      (if E x then blockRate BUDGET_SIGN ^ cost x * (if pass x then (0 : ℝ) else 1) else 0) =
      (if E x ∧ ¬ pass x then blockRate BUDGET_SIGN ^ cost x else 0) := by
    by_cases he : E x <;> by_cases hp : pass x <;> simp [he, hp]
  constructor
  · simpa only [passValue, mul_one, mul_zero, add_zero, passCoeff] using
      stage_joint_succ_fail_split E pass Good cost 1 0 A B
        (stageBadQ 0 : ℝ) (stageFailQ 0 : ℝ)
        zero_le_one le_rfl positive ordinary major bad fail
  · simpa only [failValue, mul_one, mul_zero, zero_add, failCoeff] using
      stage_joint_succ_fail_split E pass Good cost 0 1 A B
        (stageBadQ 0 : ℝ) (stageFailQ 0 : ℝ)
        le_rfl zero_le_one positive ordinary major bad fail

/-- Sum the joint estimates over the actual selected Owner widths. -/
theorem shared_owner_joint_fiber_prices {X Y : Type}
    [Fintype X] [Fintype Y] [Nonempty Y]
    (width : X → Width) (E pass : X → Prop) (cost : X → ℕ)
    (input : ∀ w, SharedOwnerJointFiberInputs w
      (fun x => E x ∧ width x = w) pass cost (Y := Y)) :
    ((𝔼 x : X, if E x ∧ pass x then blockRate BUDGET_SIGN ^ cost x else 0) ≤
      sharedWidthCap * (ownerCoeffA0Q : ℝ) *
        (𝔼 x : X, if E x then (1 : ℝ) else 0)) ∧
    ((𝔼 x : X, if E x ∧ ¬ pass x then blockRate BUDGET_SIGN ^ cost x else 0) ≤
      sharedWidthCap * (ownerCoeffF0Q : ℝ) *
        (𝔼 x : X, if E x then (1 : ℝ) else 0)) := by
  letI : Fintype Width := instFintypeWidth
  have aggregate (P : X → Prop) (M : ℝ)
      (localBound : ∀ w,
        (𝔼 x : X, if (E x ∧ width x = w) ∧ P x then
          blockRate BUDGET_SIGN ^ cost x else 0) ≤
          M * (𝔼 x : X, if E x ∧ width x = w then (1 : ℝ) else 0)) :
      (𝔼 x : X, if E x ∧ P x then blockRate BUDGET_SIGN ^ cost x else 0) ≤
        M * (𝔼 x : X, if E x then (1 : ℝ) else 0) := by
    rw [mul_comm M]
    apply expect_le_of_fibers width
    intro w
    have charge :
        (𝔼 x : X, if width x = w then
          (if E x ∧ P x then blockRate BUDGET_SIGN ^ cost x else 0) else 0) =
        (𝔼 x : X, if (E x ∧ width x = w) ∧ P x then
          blockRate BUDGET_SIGN ^ cost x else 0) := by
      refine Finset.expect_congr rfl fun x _ => ?_
      by_cases eq : width x = w <;> simp [eq]
    have mass :
        (𝔼 x : X, if width x = w then (if E x then (1 : ℝ) else 0) else 0) =
        (𝔼 x : X, if E x ∧ width x = w then (1 : ℝ) else 0) := by
      refine Finset.expect_congr rfl fun x _ => ?_
      by_cases eq : width x = w <;> simp [eq]
    rw [charge, mass, mul_comm _ M]
    exact localBound w
  have passNonneg : (0 : ℝ) ≤ (ownerCoeffA0Q : ℝ) := by
    exact_mod_cast (show (0 : ℚ) ≤ ownerCoeffA0Q by decide +kernel)
  have failNonneg : (0 : ℝ) ≤ (ownerCoeffF0Q : ℝ) := by
    exact_mod_cast (show (0 : ℚ) ≤ ownerCoeffF0Q by decide +kernel)
  have massNonneg (w : Width) :
      0 ≤ 𝔼 x : X, if E x ∧ width x = w then (1 : ℝ) else 0 :=
    Finset.expect_nonneg fun x _ => by split_ifs <;> norm_num
  constructor
  · apply aggregate
    intro w
    exact (shared_owner_joint_price_at_width w _ pass cost (input w)).1.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (zWidth_le_sharedWidthCap w) passNonneg)
        (massNonneg w))
  · apply aggregate
    intro w
    exact (shared_owner_joint_price_at_width w _ pass cost (input w)).2.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (zWidth_le_sharedWidthCap w) failNonneg)
        (massNonneg w))

#print axioms shared_owner_joint_price_at_width
#print axioms shared_owner_joint_fiber_prices
end
end Alias29.U2752.LogCap.Price

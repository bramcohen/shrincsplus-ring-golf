import SignLogCapMomentSharedOwnerJoint2752

/-! Transfer the enlarged Owner coupling to one actual reached cylinder.
See docs/reduction/SharedOwnerJointFiber2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest Alias29.SearchCost
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
open Uniform2752.CountScreen (newCT)
open Uniform2752.CountScreen.Draw (accept layer)
open Uniform2754.Calls (Width Tape needed shape)
open Finset
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem shared_owner_joint_ordinary_on_cylinder {D : Finset Query} (w : Width)
    (E pass : (D → Ans) → Prop)
    (GoodJoint : (D → Ans) × OwnerAux w → Prop)
    (cost : (D → Ans) → ℕ)
    (S : Finset D) (v : S → Ans) (one : ∀ g, E g ↔ Cyl S v g)
    {carry : ℕ} (carry_lt : carry < newCT 0) (T : ℕ)
    (ask : ℕ → List Ans → Option (Unread S × InstalledOwnerSite w))
    (dom : ∀ (z₀ : Unread S → Ans) (y₀ : OwnerAux w),
      let g := mergeCyl S v z₀
      let ω := (ordinalCouple ask T (z₀, y₀.1)).2
      let exp_tp := embedExpandedOwner w (ω, y₀.2)
      let acc := accept 0 carry (fun d => decide ((layer 0).Screened d))
      pass g → GoodJoint (g, y₀) →
        Goodn merkleNodeOf rsd (shape w) exp_tp.1.1 ∧
        cost g ≤ (ownerFixedBlocks w + 97) + needed merkleNodeOf rsd acc exp_tp.1) :
    (𝔼 p : (D → Ans) × OwnerAux w,
      if E p.1 ∧ pass p.1 ∧ GoodJoint p then
        blockRate BUDGET_SIGN ^ cost p.1 else 0) ≤
      (zWidth w * ((Uniform2752.CountScreen.data 0).multiplier : ℝ) / 10 ^ 10) *
        (𝔼 g : D → Ans, if E g then (1 : ℝ) else 0) := by
  let bound : ℝ := zWidth w * ((Uniform2752.CountScreen.data 0).multiplier : ℝ) / 10 ^ 10
  have part : ∀ g, E g ↔ ∃ _ : Unit, Cyl S v g :=
    fun g => (one g).trans ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  have disjoint : ∀ a b : Unit, ∀ g, Cyl S v g → Cyl S v g → a = b :=
    fun _ _ _ _ _ => Subsingleton.elim _ _
  have local := owner_joint_cylinder_le w S v pass GoodJoint cost carry_lt T ask dom
  have summed := expect_joint_cylinder_le E (fun _ : Unit => S) (fun _ => v)
    part disjoint
    (fun p : (D → Ans) × OwnerAux w =>
      if pass p.1 ∧ GoodJoint p then blockRate BUDGET_SIGN ^ cost p.1 else 0)
    (fun _ : Unit => bound) (fun _ => local)
  have single :
      (𝔼 p : (D → Ans) × OwnerAux w,
        if E p.1 then
          (if pass p.1 ∧ GoodJoint p then blockRate BUDGET_SIGN ^ cost p.1 else 0)
        else 0) ≤
        bound * (𝔼 g : D → Ans, if Cyl S v g then (1 : ℝ) else 0) := by
    simpa only [Fintype.sum_unique] using summed
  have event :
      (𝔼 p : (D → Ans) × OwnerAux w,
        if E p.1 ∧ pass p.1 ∧ GoodJoint p then
          blockRate BUDGET_SIGN ^ cost p.1 else 0) =
      (𝔼 p : (D → Ans) × OwnerAux w,
        if E p.1 then
          (if pass p.1 ∧ GoodJoint p then blockRate BUDGET_SIGN ^ cost p.1 else 0)
        else 0) := by
    refine Finset.expect_congr rfl fun p _ => ?_
    by_cases he : E p.1 <;> by_cases hp : pass p.1 <;>
      by_cases hg : GoodJoint p <;> simp [he, hp, hg]
  have mass :
      (𝔼 g : D → Ans, if Cyl S v g then (1 : ℝ) else 0) =
      (𝔼 g : D → Ans, if E g then (1 : ℝ) else 0) := by
    refine Finset.expect_congr rfl fun g _ => ?_
    by_cases he : E g
    · have hc := (one g).mp he
      simp [he, hc]
    · have hc : ¬ Cyl S v g := fun h => he ((one g).mpr h)
      simp [he, hc]
  calc
    _ = _ := event
    _ ≤ _ := single
    _ = _ := by rw [mass]; rfl

#print axioms shared_owner_joint_ordinary_on_cylinder
end
end Alias29.U2752.LogCap.Price

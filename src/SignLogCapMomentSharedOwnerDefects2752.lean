import SignLogCapMomentSharedOwnerJoint2752
import SignLogCapMomentStageBounds2752

/-! Pull the Owner bad and failure defect unions back to the joint tape.
See docs/reduction/SharedOwnerJointFiber2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest
open Uniform2752.SignSheet15
  (stageLoss stageBucketQ stageVetoQ stageBadQ stageFailQ stageHitQ stageLimit)
open Finset
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem shared_owner_joint_defects {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (E P : X → Prop) (G Dloss Dbkt Dveto Dmiss Dnew Dextra : X × Y → Prop)
    (coverBad : ∀ p, E p.1 → P p.1 → ¬ G p →
      Dloss p ∨ Dbkt p ∨ Dveto p ∨ Dmiss p)
    (coverFail : ∀ p, E p.1 → ¬ P p.1 →
      Dloss p ∨ Dbkt p ∨ Dveto p ∨ Dnew p ∨ Dextra p)
    (loss : (𝔼 p : X × Y, if E p.1 ∧ Dloss p then (1 : ℝ) else 0) ≤
      (stageLoss 0 : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (bucket : (𝔼 p : X × Y, if E p.1 ∧ Dbkt p then (1 : ℝ) else 0) ≤
      (stageBucketQ 0 : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (veto : (𝔼 p : X × Y, if E p.1 ∧ Dveto p then (1 : ℝ) else 0) ≤
      (stageVetoQ 0 : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (miss : (𝔼 p : X × Y, if E p.1 ∧ Dmiss p then (1 : ℝ) else 0) ≤
      (1 - (stageHitQ 0 : ℝ)) ^ (Uniform2752.CountScreen.data 0).offers *
        (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (newMiss : (𝔼 p : X × Y, if E p.1 ∧ Dnew p then (1 : ℝ) else 0) ≤
      (1 - (stageHitQ 0 : ℝ)) ^ stageLimit 0 *
        (𝔼 x : X, if E x then (1 : ℝ) else 0))
    (extra : (𝔼 p : X × Y, if E p.1 ∧ Dextra p then (1 : ℝ) else 0) ≤
      ((stageBadQ 0 : ℝ) / 8192) *
        (𝔼 x : X, if E x then (1 : ℝ) else 0)) :
    ((𝔼 p : X × Y, if E p.1 ∧ P p.1 ∧ ¬ G p then (1 : ℝ) else 0) ≤
      (stageBadQ 0 : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0)) ∧
    ((𝔼 p : X × Y, if E p.1 ∧ ¬ P p.1 then (1 : ℝ) else 0) ≤
      (stageFailQ 0 : ℝ) * (𝔼 x : X, if E x then (1 : ℝ) else 0)) := by
  let EJ : X × Y → Prop := fun p => E p.1
  let PJ : X × Y → Prop := fun p => P p.1
  have mass : (𝔼 p : X × Y, if EJ p then (1 : ℝ) else 0) =
      𝔼 x : X, if E x then (1 : ℝ) else 0 :=
    ex_fst (fun x : X => if E x then (1 : ℝ) else 0)
  have lossJ : (𝔼 p : X × Y, if EJ p ∧ Dloss p then (1 : ℝ) else 0) ≤
      (stageLoss 0 : ℝ) * (𝔼 p : X × Y, if EJ p then (1 : ℝ) else 0) := by
    rw [mass]
    exact loss
  have bucketJ : (𝔼 p : X × Y, if EJ p ∧ Dbkt p then (1 : ℝ) else 0) ≤
      (stageBucketQ 0 : ℝ) * (𝔼 p : X × Y, if EJ p then (1 : ℝ) else 0) := by
    rw [mass]
    exact bucket
  have vetoJ : (𝔼 p : X × Y, if EJ p ∧ Dveto p then (1 : ℝ) else 0) ≤
      (stageVetoQ 0 : ℝ) * (𝔼 p : X × Y, if EJ p then (1 : ℝ) else 0) := by
    rw [mass]
    exact veto
  have missJ : (𝔼 p : X × Y, if EJ p ∧ Dmiss p then (1 : ℝ) else 0) ≤
      (1 - (stageHitQ 0 : ℝ)) ^ (Uniform2752.CountScreen.data 0).offers *
        (𝔼 p : X × Y, if EJ p then (1 : ℝ) else 0) := by
    rw [mass]
    exact miss
  have newJ : (𝔼 p : X × Y, if EJ p ∧ Dnew p then (1 : ℝ) else 0) ≤
      (1 - (stageHitQ 0 : ℝ)) ^ stageLimit 0 *
        (𝔼 p : X × Y, if EJ p then (1 : ℝ) else 0) := by
    rw [mass]
    exact newMiss
  have extraJ : (𝔼 p : X × Y, if EJ p ∧ Dextra p then (1 : ℝ) else 0) ≤
      ((stageBadQ 0 : ℝ) / 8192) *
        (𝔼 p : X × Y, if EJ p then (1 : ℝ) else 0) := by
    rw [mass]
    exact extra
  have bad := hbad_of_four_defects 0 EJ PJ G Dloss Dbkt Dveto Dmiss
    coverBad lossJ bucketJ vetoJ missJ
  have fail := hfail_01_of_five_defects 0 (by decide) EJ PJ
    Dloss Dbkt Dveto Dnew Dextra coverFail lossJ bucketJ vetoJ newJ extraJ
  rw [mass] at bad fail
  dsimp only [EJ, PJ] at bad fail
  exact ⟨bad, fail⟩

#print axioms shared_owner_joint_defects
end
end Alias29.U2752.LogCap.Price

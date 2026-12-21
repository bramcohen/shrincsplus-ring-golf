import Uniform2754IncompleteSideBoundary
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward

namespace FlagWeights.Sweep

variable {D : Cover.Band Spot} {addr : Spot → ℕ} {gap stop : ℕ}
  {F G : Spot → ℚ} (S : Sweep D addr gap stop F G)
  {f : Flags → ℚ} (hf : ∀ d, 0 ≤ f d)

def source (H : Spot → ℚ) (r : ℤ) (z : Spot) (a : Flags) :=
  if edgeFlag z ∈ a then 0 else
    H z * (S.project f hf).value (addr z) (r.toNat+gap+1) (insert (edgeFlag z) a)

theorem sourceNN (H : Spot → ℚ) (nn : ∀ z, 0 ≤ H z) (r z a) :
    0 ≤ S.source hf H r z a := by
  unfold source
  split
  · exact le_rfl
  exact mul_nonneg (nn z) (sum_nonneg fun i hi =>
    mul_nonneg (Nat.cast_nonneg _) ((S.project f hf).nn i hi _))

theorem withSource (ends : Endpoints D stop addr) (hF : ∀ z, 0 ≤ F z)
    (hG : ∀ z, 0 ≤ G z) {H T : Spot → ℚ} (nn : ∀ z, 0 ≤ H z)
    (splitFee : ∀ z ∈ slotsHere 1 11, D.right z ≤ stop → T z = G z + H z)
    (boundary : ∀ z ∈ slotsHere 1 11, D.right z ≤ stop → 0 < D.left z → H z = 0) :
    StateTable D (slotsHere 1 11) gap stop (flagStep F T) f
      (Boundary.augment D ((S.project f hf).edge addr) (S.source hf H)) := by
  refine Boundary.extend (S.table ends hF hG f hf) (Int.natCast_nonneg _) ?_
    (fun r _ _ z _ _ => S.sourceNN hf H nn r z) ?_
  · intro z hz lim pos
    funext v a
    simp only [flagStep,splitFee z hz lim,boundary z hz lim pos,add_zero]
  intro r lo hi z hz _ a
  lift r to ℕ using lo
  obtain ⟨mem,⟨⟨_,cap⟩,reach,_⟩⟩ := mem_filter.mp hz
  change D.right z ≤ (stop:ℤ) at cap
  change D.left z ≤ (r:ℤ)+gap at reach
  obtain ⟨l,t⟩ := ends.aligned z mem cap
  have le : priceAtState D (slotsHere 1 11) gap stop f ((S.project f hf).edge addr)
      (D.right z) ((r:ℤ)+gap+1) ≤ (S.project f hf).value (addr z) (r+gap+1) := by
    rw [←t,show (r:ℤ)+gap+1 = ((r+gap+1:ℕ):ℤ) by omega]
    refine (S.project f hf).valueBound ends (S.terminal f hf) (by omega) ?_
    intro i h
    apply _root_.Uniform2754.SideEval.Wide.Lane.lowerQuery
    unfold _root_.Uniform2754.SideEval.Wide.Lane.Request
    rw [(S.project f hf).gaps i h]
    omega
  dsimp only
  simp only [flagStep,source,splitFee z mem cap,Int.toNat_natCast]
  split
  · simp
  rw [add_mul,←add_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le _) (nn z))

#print axioms withSource
end FlagWeights.Sweep
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

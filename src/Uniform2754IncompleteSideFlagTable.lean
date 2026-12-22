import Uniform2754IncompleteSideFlagRoot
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
namespace FlagWeights
open _root_.Uniform2754.SideEval.Wide
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000

variable {s : Four.Spec} {gap y : ℕ} {D : Cover.Band Spot} {flip : Bool}

theorem tableAt (R : s.Run gap) (g : s.Valid) (hy : y ≤ s.last)
    (last : 1024 ≤ s.last) (small : y < 2048)
    (ends : Endpoints D y (address flip))
    (right : ∀ z ∈ slotsHere 1 11, intervals.right (orient flip z) = D.right z)
    (left : ∀ z ∈ slotsHere 1 11, intervals.left (orient flip z) = D.left z)
    {f : Flags → ℚ} (hf : ∀ a, 0 ≤ f a) :
    ∃ arc, StateTable D (slotsHere 1 11) gap y
      (markStep s.age s.price (sideRate s y flip)) f arc ∧
      priceAtState D (slotsHere 1 11) gap y f arc 0 0 ≤ combined R y flip f := by
  have h := gridOfPass g hy (gap := gap) R.pass ends right
  refine ⟨_,?_,totalPrice R h hf last right⟩
  apply h.sweep.withSource hf ends _ _ (firstNN g)
  · intro z _ _
    exact markSplit s y flip z
  · intro z hz lim pos
    by_contra live
    have hz' : intervals.right (orient flip z) < 2048 := by
      rw [right z hz]
      exact lim.trans_lt (by exact_mod_cast small)
    have e := (sourceShape hz hz' live).1
    rw [left z hz] at e
    exact pos.ne' e
  · apply atLevelNN
    exact fun z => add_nonneg (Four.Spec.positive g).le (envelopeNN _ _ _ _ _)
  · apply atLevelNN
    intro z
    split
    · exact mul_nonneg (GapEdges.aliasNN _) (add_nonneg zero_le_one
        (div_nonneg (envelopeNN _ _ _ _ _) (Four.Spec.positive g).le))
    exact le_rfl

#print axioms tableAt
end FlagWeights
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

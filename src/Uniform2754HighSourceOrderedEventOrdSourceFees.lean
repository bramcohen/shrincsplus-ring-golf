import Uniform2754HighSourceOrderedEventOrdSourceMiss

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem covered_mem (a : Code.Site) (g v q depth : ℕ) :
    0 ≤ covered a g v q depth ∧ covered a g v q depth ≤ 1 := by
  unfold covered
  split
  · refine ⟨le_min zero_le_one ?_,min_le_left _ _⟩
    unfold siblingCost
    apply sum_nonneg
    intro i _
    have hx := charge_nn (show 0 ≤ 4*(q:ℚ)/2048 by positivity) depth
    unfold physical weight
    positivity
  exact ⟨le_rfl,zero_le_one⟩

def fees (c : Code.Clock) (sites : ℕ → Code.Site) (v : ℕ → Fin 4 → ℕ)
    (m depth : ℕ) : Marker.Fees where
  miss := physicalMiss c sites v m depth
  nn := by
    intro d
    unfold physicalMiss
    split
    · exact zero_le_one
    exact prod_nonneg (fun i _ => sub_nonneg.mpr (covered_mem ..).2)
  le := by
    intro d
    unfold physicalMiss
    split
    · exact le_rfl
    exact prod_le_one (fun i _ => sub_nonneg.mpr (covered_mem ..).2)
      (fun i _ => sub_le_self _ (covered_mem ..).1)

#print axioms fees
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

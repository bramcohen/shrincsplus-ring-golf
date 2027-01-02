import Uniform2754ChainRadiusProofJointShiftLightFourPrices
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.FourPool






theorem price20 : passedLive 2 0 := by
  unfold passedLive
  decide +kernel
#print axioms price20


theorem price21 : passedLive 2 1 := by
  unfold passedLive
  decide +kernel
#print axioms price21


theorem price22 : passedLive 2 2 := by
  unfold passedLive
  decide +kernel
#print axioms price22

end WideFinal
end

section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.FourPool






theorem price10 : passedLive 1 0 := by
  unfold passedLive
  decide +kernel
#print axioms price10


theorem price11 : passedLive 1 1 := by
  unfold passedLive
  decide +kernel
#print axioms price11

end WideFinal
end

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.FourPool






theorem sealedLive (d : Fin 4) (w : Window) (s : ℕ) (m : Mask)
    (first : m ∈ Bands.first d) (hs : s ≤ w.k) (hx : w.k+w.x ≤ 4) (hc : w.k ≤ 2) :
    cached gridUnit 4 d w s m 0 ≤ liveLimit w.k s := by
  refine (fourLiveBound gridUnit d w s m first hs).trans ?_
  have hm : m.Nonempty := ⟨d,(mem_filter.mp (mem_filter.mp first).1).2⟩
  have h0 := card_pos.mpr hm
  have h4 : m.card ≤ 4 := by simpa using card_le_univ m
  have passed : passedLive w.k s := by
    generalize w.k = c at hs hc ⊢
    interval_cases c <;> interval_cases s
    · exact price00
    · exact price10
    · exact price11
    · exact price20
    · exact price21
    · exact price22
  have a := passed ⟨w.x,by omega⟩ ⟨m.card-1,by omega⟩
  simpa only [Nat.sub_add_cancel h0] using a
#print axioms sealedLive

end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

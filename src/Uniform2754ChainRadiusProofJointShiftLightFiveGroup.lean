import Uniform2754ChainRadiusProofJointShiftLightFiveFlatLive2
import Uniform2754ChainRadiusProofJointShiftLightFiveFlatLive3
import Uniform2754ChainRadiusProofJointShiftLightFiveFlatLive4
import Uniform2754ChainRadiusProofJointShiftLightFiveFlatLive5
import Uniform2754ChainRadiusProofJointShiftLightFiveFlatPend2
import Uniform2754ChainRadiusProofJointShiftLightFiveFlatPend3
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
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
open Bands.Cohorts.ChainRim.Adjusted.Tight.FiveTightPool




theorem allFlatLive5 (g D j a : ℕ) (hg : g≤4) (low : 2≤D) (high : D≤5)
    (cap : D+a≤5) (hj : j≤5) :
    fiveGroup D j a 1 g = flatLive5 g D j a := by
  have ha : a ≤ 3 := by omega
  interval_cases D <;> interval_cases a <;> try omega
  · exact flatLive5_2_0 ⟨g,by omega⟩ ⟨j,by omega⟩
  · exact flatLive5_2_1 ⟨g,by omega⟩ ⟨j,by omega⟩
  · exact flatLive5_2_2 ⟨g,by omega⟩ ⟨j,by omega⟩
  · exact flatLive5_2_3 ⟨g,by omega⟩ ⟨j,by omega⟩
  · exact flatLive5_3_0 ⟨g,by omega⟩ ⟨j,by omega⟩
  · exact flatLive5_3_1 ⟨g,by omega⟩ ⟨j,by omega⟩
  · exact flatLive5_3_2 ⟨g,by omega⟩ ⟨j,by omega⟩
  · exact flatLive5_4_0 ⟨g,by omega⟩ ⟨j,by omega⟩
  · exact flatLive5_4_1 ⟨g,by omega⟩ ⟨j,by omega⟩
  · exact flatLive5_5_0 ⟨g,by omega⟩ ⟨j,by omega⟩

theorem allFlatPend5 (g D j a : ℕ) (hg : g≤4) (low : 2≤D) (high : D≤3)
    (cap : D+a≤5) (hj : j≤5) :
    fastPend5 g D j a = flatPend5 g D j a := by
  have ha : a ≤ 3 := by omega
  interval_cases D <;> interval_cases a <;> try omega
  · exact flatPend5_2_0 ⟨g,by omega⟩ ⟨j,by omega⟩
  · exact flatPend5_2_1 ⟨g,by omega⟩ ⟨j,by omega⟩
  · exact flatPend5_2_2 ⟨g,by omega⟩ ⟨j,by omega⟩
  · exact flatPend5_2_3 ⟨g,by omega⟩ ⟨j,by omega⟩
  · exact flatPend5_3_0 ⟨g,by omega⟩ ⟨j,by omega⟩
  · exact flatPend5_3_1 ⟨g,by omega⟩ ⟨j,by omega⟩
  · exact flatPend5_3_2 ⟨g,by omega⟩ ⟨j,by omega⟩

def FrontFivePending := ∀ d : Fin 4, ∀ m : Mask, d ∈ m → FrontDue5 d m
def RearFivePending := ∀ v : Mask, ∀ l a, l≤2 → a≤3 → RearDue5 (lateClass v l) v a

theorem liveFlat5 (d : Fin 4) (b : ℕ) (m : Mask) (first : m ∈ Bands.first d) :
    MenuBound 5 0 b d m flatLive5 := by
  intro v lim D j a small low budget cap hj
  have hg : v.card≤4 := by simpa using card_le_univ v
  have hf : m.card≤4 := by simpa using card_le_univ m
  rw [← allFlatLive5 _ _ _ _ hg low (by omega) cap hj]
  exact (fiveGroupLe d b lim m v D j a first (by omega) cap).trans (fiveMono D j a _ _ hf)

theorem dueFlat5 (d : Fin 4) (b : ℕ) (m : Mask) (hm : d ∈ m) (hb : b≤3)
    (F : FrontFivePending) (G : RearFivePending) :
    MenuBound 5 1 b d m flatPend5 := by
  intro v lim D j a small low budget cap hj
  have hg : v.card≤4 := by simpa using card_le_univ v
  rw [← allFlatPend5 _ _ _ _ hg low (by omega) cap hj, ← fastPendEq5 v.card D j a cap]
  exact dueGroupLe5 d lim b D m v j a (F d m hm) (G v lim a (by omega) (by omega)) cap low budget hb

#print axioms liveFlat5
#print axioms dueFlat5
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius


import Uniform2754ChainRadiusProofJointShiftFront
import Uniform2754ChainRadiusProofJointShiftBack
import Uniform2754ChainRimStack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial





namespace MenuDP

namespace Shift

def actualRaw4 (μ : ℕ) : Raw where
  F := fun q d count m big l j => (initialRows4 μ q d count m big l 0 j : ℚ) / factor l 0
  G := fun q n v big s e j => (finalRows4 q n v big e s j : ℚ) / factor e s


theorem front4 (μ q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (b : Region) (r : ℕ) :
    Bounds q (input4 μ q d count m) (earlyPart (shell q) b q r)
      ((actualRaw4 μ).expand.P q d count m b r) := by
  have x : earlyPart (shell q) b q r = fun x => leftFeature b q r (rawFirst q b.high x) :=
    funext (leftExact b q r)
  rw [x]
  unfold input4
  refine boundFeature (earlyFinite ..) _ _ _ _ _ ?_
  intro l hl j hj
  change |input4 μ q d count m (fun x => rawFirst q b.high x l j)| ≤ _
  rw [earlyEq4]
  apply (le_div_iff₀ (factorOk l 0)).mpr
  simpa only [pow_zero,mul_one] using initialOk4 μ q d count m b.high l hl 0 j

theorem rear4 (μ q : ℕ) (d : Fin 4) (n : ℕ) (v : Mask) (b : Region) (s r : ℕ) :
    Bounds q (lateQuote q q n v (program q d)) (latePart (shell4 q) b q s r)
      ((actualRaw4 μ).expand.T q d n v b s r) := by
  have x : latePart (shell4 q) b q s r = fun x => rightFeature b q s r (rawLast4 q b.high s x) :=
    funext (rightExact4 b q s r)
  rw [x,lateSame q n v d]
  refine boundFeature (lateFinite ..) _ _ _ _ _ ?_
  intro e he j hj
  rw [lastEq4]
  apply (le_div_iff₀ (factorOk e s)).mpr
  simpa only [pow_zero,mul_one] using finalOk4 q (lateClass v n) v b.high e he s j

#print axioms front4
#print axioms rear4
end Shift
end MenuDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow

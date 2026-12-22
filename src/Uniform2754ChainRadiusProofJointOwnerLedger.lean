import Uniform2754ChainRadiusProofJointOwnerUnmuted
import Uniform2754ChainRadiusProofJointOwnerRounded
import Uniform2754ChainRadiusProofJointLedger
import Uniform2754ChainRadiusProofJointOwnerBookMenu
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

def baselineBook : TariffBook := unmuted gridUnit (roundedBook gridUnit)

theorem baselinePaid : TariffBookPaid gridUnit baselineBook :=
  unmutedPaid (by decide) (positiveOf (roundedPaid gridUnit (by decide)))

def componentCost (B : TariffBook) (i : Fin 28) : ℚ :=
  ∑ j ∈ secondaryBands,
    (∑ k, Load.commonPrice k i * lossRate (restricted j (familyDeck gridUnit B)) k i) * 10^6

theorem componentSum (B : TariffBook) :
    dutyPrice (familyDeck gridUnit B) = ∑ i,componentCost B i := by
  unfold dutyPrice componentCost tableCost
  symm
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [←sum_mul,sum_comm]

theorem bookRetain [Fact _root_.Uniform2754.WarmReplay] (B : TariffBook) (h : TariffBookPaid gridUnit B)
    {unit : ℕ} (hu : 0 < unit) :
    (∑ i : Fin 26, retainedAt i) ≤ directPrice unit (fun _ q d => directWord q d)
      + (∑ i,componentCost B i) + 123/1000 := by
  rw [←componentSum]
  exact familyRetain gridUnit B h hu

theorem baselineRetain [Fact _root_.Uniform2754.WarmReplay] {unit : ℕ} (hu : 0 < unit) :
    (∑ i : Fin 26, retainedAt i) ≤ directPrice unit (fun _ q d => directWord q d)
      + (∑ i,componentCost baselineBook i) + 123/1000 :=
  bookRetain baselineBook baselinePaid hu

theorem withGridRetain [Fact _root_.Uniform2754.WarmReplay] {W : FullGrid} (paid : DegreePaid W) {unit : ℕ} (hu : 0 < unit) :
    (∑ i : Fin 26, retainedAt i) ≤ directPrice unit (fun _ q d => directWord q d)
      + (∑ i,componentCost (insertGrid W baselineBook) i) + 123/1000 :=
  bookRetain _ (joinPaid paid baselinePaid) hu

theorem ownerTarget [Fact _root_.Uniform2754.WarmReplay] {B : TariffBook} (h : TariffBookPaid gridUnit B) {q : Fin 28 → ℚ}
    (cost : ∀ i : Fin 28, 3 ≤ i.val+1 → componentCost B i ≤ q i)
    (budget : (∑ i ∈ univ.filter (fun i : Fin 28 => 3 ≤ i.val+1),q i) ≤ target)
    {unit : ℕ} (hu : 0 < unit) :
    (∑ i : Fin 26, retainedAt i) ≤ directPrice unit (fun _ q d => directWord q d)
      + target + 123/1000 := by
  refine (bookRetain B h hu).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  rw [←sum_filter_add_sum_filter_not _ (fun i : Fin 28 => 3 ≤ i.val+1)]
  have zero (i : Fin 28) (he : i.val+1 ≤ 2) : componentCost B i = 0 := by
    simp [componentCost,lossRate,he]
  rw [sum_eq_zero (s:=univ.filter (fun i : Fin 28 => ¬ 3 ≤ i.val+1)) (fun i hi =>
    zero i (by have := (mem_filter.mp hi).2;omega)),add_zero]
  exact (sum_le_sum fun i hi => cost i (mem_filter.mp hi).2).trans budget

#print axioms ownerTarget
#print axioms baselineRetain
#print axioms withGridRetain
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

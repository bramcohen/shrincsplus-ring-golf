import Uniform2754ChainRadiusProofTenInvoice
import Uniform2754ChainRimForecast
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
open PhysicalSum.ChainRim.PackedRow

def chargedDeck : LossDeck := deck (continuation tenMenus) (onLast tenMenus)

def rowCharge (i : Fin 28) : ℚ :=
  ∑ j ∈ secondaryBands,
    (∑ k, Load.commonPrice k i * lossRate (restricted j chargedDeck) k i) * 10^6

theorem charges : dutyPrice chargedDeck = ∑ i,rowCharge i := by
  unfold dutyPrice rowCharge tableCost
  symm
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [←sum_mul,sum_comm]

theorem zeroCharge (i : Fin 28) (small : i.val+1 ≤ 2) : rowCharge i = 0 := by
  simp [rowCharge,lossRate,small]

def target : ℚ := 117578906 / 10^6

theorem allocation {q : Fin 28 → ℚ}
    (cost : ∀ i : Fin 28, 3 ≤ i.val+1 → rowCharge i ≤ q i)
    (budget : (∑ i ∈ univ.filter (fun i : Fin 28 => 3 ≤ i.val+1),q i) ≤ target) :
    dutyPrice chargedDeck ≤ target := by
  rw [charges,←sum_filter_add_sum_filter_not _ (fun i : Fin 28 => 3 ≤ i.val+1)]
  rw [sum_eq_zero (s:=univ.filter (fun i : Fin 28 => ¬ 3 ≤ i.val+1)) (fun i hi =>
    zeroCharge i (by have := (mem_filter.mp hi).2;omega)),add_zero]
  exact (sum_le_sum fun i hi => cost i (mem_filter.mp hi).2).trans budget

theorem retain [Fact _root_.Uniform2754.WarmReplay] {unit : ℕ} (hu : 0 < unit) :
    (∑ i : Fin 26,retainedAt i) ≤
      directPrice unit (fun _ q d => directWord q d) + (∑ i, rowCharge i) + 123/1000 := by
  rw [←charges]
  exact exactPrice hu tenDue

#print axioms retain
#print axioms allocation

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

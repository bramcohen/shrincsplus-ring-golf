import Uniform2754ChainWarmProofBulkFronts
import Uniform2754ChainWarmProofBulkRears
import Uniform2754ChainWarmProofQ3Roll
import Uniform2754ChainWarmProofQ3Start
import Uniform2754ChainWarmProofQ3Check
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Bulk
theorem checkedQ3 :
    localCharge (2^500) 2 poolPolicy ≤ 147525/10^9 :=
  (pooledInvoice ⟨frontMenu,backMenu⟩ panelChecks initialCheck allRolls).trans billQ3

theorem loadThree : Tight.Witness (2^500) 2 (147525/10^9) :=
  ⟨poolPolicy, checkedQ3⟩

/-- One checked price and 25 provisional per-load replay ceilings. -/
def groupedCaps (i : Fin 28) :=
  (([0, 0, 147525, 99116, 1428583, 11642463, 64108579, 262781595, 853598639, 2256415781, 5125425506, 10292532129, 18271833635, 29414166232, 41678218098, 52980290719, 62166914690, 71785742773, 76795994329, 81614858944, 82970191792, 79276542692, 68465056577, 62246217211, 57576617040, 45316471310, 48051140652, 34196414445] : List ℕ).getD i.val 0 : ℚ) / 10^9

theorem groupedTotal : ∑ i, groupedCaps i = 931674851055 / 10^9 := by decide +kernel

theorem afterThree [Fact _root_.Uniform2754.WarmReplay] (now : Current) {E : LossDeck} (due : Due guide E)
    (delta : Fin 28 → ℚ) (zero : ∀ i : Fin 28,i.val+1 ≤ 3 → delta i = 0)
    (ok : ∀ i : Fin 28, 4 ≤ i.val+1 → Tight.Witness (2^500) i (groupedCaps i + delta i)) :
    (∑ i : Fin 26,retainedAt i) ≤ 931674851055/10^9 + (∑ i,delta i) + dutyPrice E + 123/1000 := by
  have full : ∀ i : Fin 28, 3 ≤ i.val+1 → Tight.Witness (2^500) i (groupedCaps i + delta i) := by
    intro i hi
    by_cases c : i.val+1 ≤ 3
    · rw [zero i c,add_zero]
      have z : i=2 := by apply Fin.ext;change i.val=2;omega
      subst i
      exact loadThree
    exact ok i (by omega)
  obtain ⟨keep,h⟩ := glue (y:=fun i => groupedCaps i + delta i) full
  have hu : 0 < (2:ℕ)^500 := by positivity
  refine (sharedInvoice now hu (covers hu keep) due).trans
    (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [total,←groupedTotal,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases c : i.val+1 ≤ 2
  · simp only [charge,planRate,if_pos c,mul_zero,sum_const_zero,zero_mul,zero i (by omega),add_zero]
    unfold groupedCaps
    positivity
  exact h i (by omega)

#print axioms checkedQ3
#print axioms afterThree


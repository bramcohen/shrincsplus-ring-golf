import Uniform2754ChainRimBooks
import Uniform2754ChainRimDominates
import Mathlib.Algebra.Polynomial.Degree.Lemmas
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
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
open PhysicalSum.ChainRim (guide)

def primaryBands := univ.filter fun j : Band => j.val < 3
def secondaryBands := univ.filter fun j : Band => ¬j.val < 3

def directPrice (unit : ℕ) (Y : Tables) :=
  tableCost (accountRate (lanes shelf unit) (finalLane HistU16B8N1.catalogue unit) Y) * 10^6

def dutyPrice (E : LossDeck) :=
  ∑ j ∈ secondaryBands, tableCost (lossRate (restricted j E)) * 10^6

theorem combinedPrice {unit : ℕ} (hu : 0 < unit) (Y : Tables) (E : LossDeck) :
    retainedPrice (fun _ => Y) E ≤ directPrice unit Y + dutyPrice E + 123/1000 := by
  unfold retainedPrice
  rw [←sum_filter_add_sum_filter_not _ (fun j : Band => j.val < 3)]
  refine add_le_add (add_le_add ?_ ?_) le_rfl
  · refine le_trans (b := (∑ j ∈ primaryBands,tableCost (directEstimate j Y))*10^6) ?_
      (mul_le_mul_of_nonneg_right (directRanks hu _ _) (by norm_num))
    rw [sum_mul]
    exact sum_le_sum fun j hj => by rw [amount,if_pos (mem_filter.mp hj).2]
  unfold dutyPrice secondaryBands
  exact sum_le_sum fun j hj => by rw [amount,if_neg (mem_filter.mp hj).2]

theorem packedPrice [Fact _root_.Uniform2754.WarmReplay] (W : Library) (ready : W.Ready) {unit : ℕ} (hu : 0 < unit)
    {E : LossDeck} (due : Due guide E) :
    (∑ i : Fin 26,retainedAt i) ≤
      directPrice unit (fun _ q d => W.word q d) + dutyPrice E + 123/1000 :=
  (retained (W.valid ready) due).trans (combinedPrice hu _ E)

theorem exactPrice [Fact _root_.Uniform2754.WarmReplay] {unit : ℕ} (hu : 0 < unit) {E : LossDeck} (due : Due guide E) :
    (∑ i : Fin 26,retainedAt i) ≤
      directPrice unit (fun _ q d => directWord q d) + dutyPrice E + 123/1000 :=
  (retained validated due).trans (combinedPrice hu _ E)

#print axioms packedPrice


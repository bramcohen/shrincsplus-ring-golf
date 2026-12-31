import Uniform2754WarmNumerals
import Uniform2754ChainWarmProofTraceLagHornerThermogram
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

namespace Forward.RoundedRates.Send
namespace Sleep

namespace PackedRates
set_option maxHeartbeats 400000000
set_option maxRecDepth 40000
private def initialWords : Array ℕ := #[baseWord 0, baseWord 1, baseWord 2, baseWord 3, baseWord 4, baseWord 5, baseWord 6]

def code (c : ℕ) := initialWords.getD c 0

theorem ok0 : fits 0 ∧ baseWord 0 = code 0 := by unfold fits; decide +kernel
theorem ok1 : fits 1 ∧ baseWord 1 = code 1 := by unfold fits; decide +kernel
theorem ok2 : fits 2 ∧ baseWord 2 = code 2 := by unfold fits; decide +kernel
theorem ok3 : fits 3 ∧ baseWord 3 = code 3 := by unfold fits; decide +kernel
theorem ok4 : fits 4 ∧ baseWord 4 = code 4 := by unfold fits; decide +kernel
theorem ok5 : fits 5 ∧ baseWord 5 = code 5 := by unfold fits; decide +kernel
theorem ok6 : fits 6 ∧ baseWord 6 = code 6 := by unfold fits; decide +kernel

theorem ready (c : ℕ) (hc : c < 7) : fits c ∧ baseWord c = code c := by
  interval_cases c <;> first | exact ok0 | exact ok1 | exact ok2 | exact ok3 | exact ok4 | exact ok5 | exact ok6

#print axioms ready

import RetainCommonWidth2752
import Uniform2754ChainRadiusProofJointShiftLightTop
import Uniform2754ChainRadiusProofJointShiftLightTotal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

open Reentry.Partial Reentry.Partial.Flex
open PhysicalSum.ChainRim.Duty.LatePair.Joint
namespace Terminal
open Sweep
open Bulk.Capped (grid validated)

def loadCuts (S : Thresholds) (t : Fin 28) : Thresholds :=
  if t.val ≤ 18 then settingsAt t else S

theorem loadStructure (S : Thresholds) (t : Fin 28) (ht : 6 ≤ t.val+1)
    (ok : 19 ≤ t.val → Reuse.Check grid S t)
    (store : 19 ≤ t.val → Reuse.ready grid S t) :
    joined t ≤ ∑ p ∈ range 8, subtotal grid (loadCuts S t) t p := by
  unfold loadCuts
  split
  next low => exact (joined_eq_sum t (by omega) low).le
  next high =>
    have lo : 19 ≤ t.val := by omega
    have he : joined t = measured t := by
      obtain ⟨v,hv⟩ := t
      change 19 ≤ v at lo
      interval_cases v <;> rfl
    rw [he]
    exact entire grid S t (flightUpper grid validated S t (ok lo) (store lo))

theorem measuredRows
    (three : measured 2 ≤ 350957700/10^9)
    (four : measured 3 ≤ 54626071/10^9)
    (five : measured 4 ≤ 976935797/10^9)
    (rows : ∀ t : Fin 28, 6 ≤ t.val+1 → joined t ≤ refinedCap t) :
    dutyPrice (naturalDeck gridUnit) ≤ 114847216979 / 10^9 := by
  refine measuredBound.trans ?_
  rw [← refinedSum]
  apply sum_le_sum
  intro t _
  by_cases h : t.val+1 ≤ 2
  · simp only [measured, forwardRate, if_pos h, mul_zero, sum_const_zero, zero_mul]
    unfold refinedCap
    positivity
  by_cases hi : 6 ≤ t.val+1
  · exact (joinedBound t).trans (rows t hi)
  have small : t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases small with rfl | rfl | rfl
  · exact three.trans (by decide +kernel)
  · exact four.trans (by decide +kernel)
  · exact five.trans (by decide +kernel)

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

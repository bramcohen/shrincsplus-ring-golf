import Uniform2754LightFirstFour
import Uniform2754ChainRadiusProofJointShiftLightFiveResolve
import Uniform2754ChainRadiusProofJointShiftLightFiveSeal

/-! UNTESTED. The merged row bound applies to the whole digit sum.
For the first source the pending seed vanishes from occupancy two. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

theorem merged_five_le (i : Fin 3) (h j : Bool) (w : Window) (hw : domain 5 w) :
    (∑ d : Fin 4, fast 5 gridUnit i 5 d h j w) ≤ fiveSeed (h || j) w.k := by
  have tag : Reuse.Later.tagged 5 w := by
    obtain ⟨v, a, b, c, x, y, z⟩ := hw
    exact ⟨v, by omega, by omega, by omega, x, y, z⟩
  refine le_trans ?_ (FiveCandidate.fiveEntry (h || j) w tag)
  unfold rowCharge fast
  rw [sumTo_eq, sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum]
  exact MergedOK.collectMerged
    (FiveCandidate.fiveMenus WideFinal.completeFront5 WideFinal.completeRear5) i 0 h j w x

def firstFiveLimit : ℕ → ℕ
  | 0 => 2^144 * 12 / 10^20 + 1
  | 1 => 2^144 * 10 / 10^20 + 1
  | _ => 0

theorem first_five_seed (k : ℕ) :
    2^144 * fiveSeed true k ≤ firstFiveLimit k * rowUnit gridUnit 5 := by
  match k with
  | 0 => exact four_round (2^144) 12 (rowUnit gridUnit 5) (10^20) (by decide)
  | 1 => exact four_round (2^144) 10 (rowUnit gridUnit 5) (10^20) (by decide)
  | n+2 => simp [fiveSeed, firstFiveLimit]

theorem firstSource_five : FirstSource 5 (fun w => firstFiveLimit w.k) := by
  intro i w hw
  exact (Nat.mul_le_mul_left (2^144) (merged_five_le i false true w hw)).trans
    (first_five_seed w.k)

#print axioms merged_five_le
#print axioms firstSource_five
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

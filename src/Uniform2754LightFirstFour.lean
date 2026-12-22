import Uniform2754T2Sources
import Uniform2754ChainRadiusProofJointShiftLightFourTotal
import Uniform2754ChainRadiusProofJointShiftLightSumReceipt

/-! UNTESTED. Apply the shared menu bound after summing the four
digits. Only three nonzero first-source limits remain. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

theorem merged_four_le (i : Fin 3) (h j : Bool) (w : Window) (hw : domain 4 w) :
    (∑ d : Fin 4, fast 5 gridUnit i 4 d h j w) ≤ fourSeed (h || j) w.k := by
  have tag : Reuse.Later.tagged 4 w := by
    obtain ⟨v, a, b, c, x, y, z⟩ := hw
    exact ⟨v, by omega, by omega, by omega, x, y, z⟩
  refine le_trans ?_ (fourEntry (h || j) w tag)
  unfold rowCharge fast
  rw [sumTo_eq, sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum]
  exact MergedOK.collectMerged fourMenus i 0 h j w x

theorem four_round (a c R m : ℕ) (hm : 0 < m) :
    a * (c * R / m) ≤ (a * c / m + 1) * R := by
  have bound : a * c ≤ m * (a * c / m + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have he := Nat.div_add_mod (a*c) m
    have hl := Nat.mod_lt (a*c) hm
    omega
  apply Nat.le_of_mul_le_mul_left _ hm
  calc m * (a * (c * R / m)) = a * (m * (c * R / m)) := by ac_rfl
    _ ≤ a * (c * R) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ = a * c * R := (Nat.mul_assoc _ _ _).symm
    _ ≤ m * (a * c / m + 1) * R := Nat.mul_le_mul_right _ bound
    _ = _ := Nat.mul_assoc _ _ _

def firstFourLimit : ℕ → ℕ
  | 0 => 2^144 * 2 / 10^20 + 1
  | 1 => 2^144 * 4 / 10^20 + 1
  | 2 => 2^144 * 5 / 10^20 + 1
  | _ => 0

theorem first_four_seed (k : ℕ) :
    2^144 * fourSeed true k ≤ firstFourLimit k * rowUnit gridUnit 4 := by
  match k with
  | 0 => exact four_round (2^144) 2 (rowUnit gridUnit 4) (10^20) (by decide)
  | 1 => exact four_round (2^144) 4 (rowUnit gridUnit 4) (10^20) (by decide)
  | 2 => exact four_round (2^144) 5 (rowUnit gridUnit 4) (10^20) (by decide)
  | n+3 => simp [fourSeed, firstFourLimit]

theorem firstSource_four : FirstSource 4 (fun w => firstFourLimit w.k) := by
  intro i w hw
  exact (Nat.mul_le_mul_left (2^144) (merged_four_le i false true w hw)).trans
    (first_four_seed w.k)

#print axioms merged_four_le
#print axioms firstSource_four
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

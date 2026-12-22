import Uniform2754LightTerminalFive
import Uniform2754LightGroupMenu

/-! UNTESTED. The six group prices pay every load-five terminal limit.  Occupancy three (`520`) fits the group of
occupancy two (`1110`), larger false counts and true counts from two on have limit zero.  Same shape as
`terminalPrice_four_grouped`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
namespace Sources

def fiveGroupLimit (g : ℕ) :=
  if g < 3 then terminalFiveLimit false g else terminalFiveLimit true (g-3)

theorem terminalFive_false_three_le :
    terminalFiveLimit false 3 ≤ terminalFiveLimit false 2 := by
  unfold terminalFiveLimit
  exact Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by norm_num))) 1

theorem terminalFive_false_zero (k : ℕ) (hk : 4 ≤ k) : terminalFiveLimit false k = 0 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hk
  rw [hn, Nat.add_comm]
  rfl

theorem terminalFive_true_zero (k : ℕ) (hk : 2 ≤ k) : terminalFiveLimit true k = 0 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hk
  rw [hn, Nat.add_comm]
  rfl

theorem terminalPrice_five_grouped :
    TerminalPrice 5 (groupMenu fiveGroupLimit) (fun h w => terminalFiveLimit h w.k) := by
  apply terminalPrice_of_groups
  intro h w _
  change terminalFiveLimit h w.k ≤ fiveGroupLimit (groupOf h w.k)
  cases h
  · have e : groupOf false w.k = min w.k 2 := by simp [groupOf, Bool.toNat]
    rw [e, fiveGroupLimit, if_pos (by omega)]
    by_cases hk : w.k ≤ 2
    · rw [min_eq_left hk] <;> exact le_rfl
    · rw [min_eq_right (by omega : 2 ≤ w.k)]
      by_cases h3 : w.k = 3
      · rw [h3]
        exact terminalFive_false_three_le
      · rw [terminalFive_false_zero w.k (by omega)]
        exact Nat.zero_le _
  · by_cases hk : w.k ≤ 1
    · have e : groupOf true w.k = 3 + w.k := by
        simp [groupOf, Bool.toNat, min_eq_left (by omega : w.k ≤ 2)]
      rw [e, fiveGroupLimit, if_neg (by omega), Nat.add_sub_cancel_left] <;> exact le_rfl
    · rw [terminalFive_true_zero w.k (by omega)]
      exact Nat.zero_le _

#print axioms terminalPrice_five_grouped
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

import Uniform2754LightTerminalFour
import Uniform2754LightGroupMenu
import Uniform2754LightJoinedTickets

/-! UNTESTED. Each flag has three prices. Occupancies beyond two
have zero terminal charge and can share the third price. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

def fourGroupLimit (g : ℕ) :=
  if g < 3 then terminalFourLimit false g else terminalFourLimit true (g-3)

theorem terminalPrice_four_grouped :
    TerminalPrice 4 (groupMenu fourGroupLimit) (fun h w => terminalFourLimit h w.k) := by
  apply terminalPrice_of_groups
  intro h w _
  change terminalFourLimit h w.k ≤ fourGroupLimit (groupOf h w.k)
  by_cases hk : w.k ≤ 2
  · rw [groupOf, min_eq_left hk]
    cases h
    · change terminalFourLimit false w.k ≤ fourGroupLimit (3*0+w.k)
      rw [Nat.mul_zero, Nat.zero_add, fourGroupLimit, if_pos (by omega)] <;> exact le_rfl
    · change terminalFourLimit true w.k ≤ fourGroupLimit (3*1+w.k)
      rw [Nat.mul_one, fourGroupLimit, if_neg (by omega), Nat.add_sub_cancel_left] <;> exact le_rfl
  · have h0 : terminalFourLimit h w.k = 0 := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 3 ≤ w.k by omega)
      rw [hn, Nat.add_comm]
      cases h <;> rfl
    exact h0.le.trans (Nat.zero_le _)

theorem joined_four_of_charges (p : Fin 3 → ℕ → Menu)
    (base : ∀ i, p i 0 = groupMenu fourGroupLimit)
    (step : ∀ i, ∀ m < 6, Stage (Event.width i) (7-(m+1)) 4 (p i (m+1)) (p i m))
    (bill : ℕ → ℕ → (ℕ × ℕ) × ℕ) (ceiling : ℕ)
    (ordinary : Fin 3 → ℕ → Window → ℕ) (wild : Fin 3 → ℕ → ℕ → ℕ)
    (prefixes : ∀ i : Fin 3, ∀ j ≤ 6, ∀ k ≤ 4, prefixSlice 4 k
      (Reuse.prescribed grid (Event.width i) 4 (settings4 i 3).1 (settings4 i 3).2 j)
      (ordinary i j) (wild i j) = true)
    (charges : ∀ i : Fin 3, ∀ a < 8, ticketCharge (Event.width i) 4
      (fun w => firstFourLimit w.k) (p i) (fun r => (bill (7-r) i.val).1)
      (ordinary i) (wild i) a = true)
    (check : checkedUnits bill (billWeight 3) ceiling = true) :
    joined 3 ≤ (ceiling : ℚ) / 10^9 := by
  refine joined_of_charges 3 (by decide) (by decide) (fun w => firstFourLimit w.k)
    (fun h w => terminalFourLimit h w.k) p firstSource_four terminalSource_four
    ?_ step bill ceiling ordinary wild prefixes charges check
  intro i
  rw [base i]
  exact terminalPrice_four_grouped

#print axioms joined_four_of_charges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

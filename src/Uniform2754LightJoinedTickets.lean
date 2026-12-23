import Uniform2754LightTicketPrice
import Uniform2754LightJoinedSplit

/-! UNTESTED. Use the existing stored columns at loads three through
nineteen. Each width uses the same bill for ticket and rounding checks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open _root_.Uniform2754.LightRecordCeiling
open PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

theorem ready_settingsAt (t : Fin 28) (lo : 2 ≤ t.val) (hi : t.val ≤ 18) :
    Reuse.ready grid (settingsAt t) t := by
  obtain ⟨v, hv⟩ := t
  simp only at lo hi
  interval_cases v
  · exact source3
  · exact source4
  · exact source5
  · exact source6
  · exact source7
  · exact source8
  · exact source9
  · exact source10
  · exact source11
  · exact source12
  · exact source13
  · exact source14
  · exact source15
  · exact source16
  · exact source17
  · exact source18
  · exact source19

theorem joined_of_charges (t : Fin 28) (lo : 2 ≤ t.val) (hi : t.val ≤ 18)
    (L : Window → ℕ) (Z : Bool → Window → ℕ) (p : Fin 3 → ℕ → Menu)
    (first : FirstSource (t.val+1) L) (terminal : TerminalSource (t.val+1) Z)
    (price : ∀ i, TerminalPrice (t.val+1) (p i 0) Z)
    (step : ∀ i, ∀ m < 6, Stage (Event.width i) (7-(m+1)) (t.val+1) (p i (m+1)) (p i m))
    (bill : ℕ → ℕ → (ℕ × ℕ) × ℕ) (ceiling : ℕ)
    (ordinary : Fin 3 → ℕ → Window → ℕ) (wild : Fin 3 → ℕ → ℕ → ℕ)
    (prefixes : ∀ i : Fin 3, ∀ j ≤ 6, ∀ k ≤ t.val+1, prefixSlice (t.val+1) k
      (Reuse.prescribed grid (Event.width i) (t.val+1) (settingsAt t i t).1 (settingsAt t i t).2 j)
      (ordinary i j) (wild i j) = true)
    (charges : ∀ i : Fin 3, ∀ a < 8, ticketCharge (Event.width i) (t.val+1) L (p i)
      (fun r => (bill (7-r) i.val).1) (ordinary i) (wild i) a = true)
    (check : checkedUnits bill (billWeight t) ceiling = true) :
    joined t ≤ (ceiling : ℚ) / 10^9 := by
  refine load_of_checkedUnits grid (settingsAt t) t (by omega) (joined t)
    (le_of_eq (joined_eq_sum t lo hi)) L Z p first terminal price step bill ceiling ?_ check
  intro i
  exact TicketRecords.of_charges grid (settingsAt t) t (ready_settingsAt t lo hi) i L (p i)
    (fun r => (bill (7-r) i.val).1) (ordinary i) (wild i) (prefixes i) (charges i)

#print axioms ready_settingsAt
#print axioms joined_of_charges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

import Uniform2754LightFirstFour
import Uniform2754LightGroupMenu
import Uniform2754LightJoinedTickets

/-! UNTESTED. A single price for each of the six groups can be
checked against the packed rows and used directly in the menu. -/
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

theorem terminalPrice_four_grouped (limit : ℕ → ℕ) :
    TerminalPrice 4 (groupMenu limit) (fun h w => limit (groupOf h w.k)) :=
  terminalPrice_of_groups 4 _ limit (fun _ _ _ => le_rfl)

theorem joined_four_of_charges (limit : ℕ → ℕ)
    (first : PackedFirst 4 (fun w => firstFourLimit w.k))
    (last : PackedTerminal 4 (fun h w => limit (groupOf h w.k)))
    (p : Fin 3 → ℕ → Menu)
    (base : ∀ i, p i 0 = groupMenu limit)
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
    (fun h w => limit (groupOf h w.k)) p first.source last.source
    ?_ step bill ceiling ordinary wild prefixes charges check
  intro i
  rw [base i]
  exact terminalPrice_four_grouped limit

#print axioms joined_four_of_charges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

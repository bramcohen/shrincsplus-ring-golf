import Uniform2754LightComputedReceipt
import Uniform2754LightLateOfFlight

/-! UNTESTED. `terminal_of_computed` with the late rows replaced by their source: one `Reuse.Check grid (cuts t) t` for
each load `t >= 19`. The late rows of the fitted tile data are `lateOfFlight` of those checks, since the fitted tile
data keep the cuts of the seed (`fittedTiles_cuts` holds by `rfl`). The remaining inputs are the base menus, the cuts,
the three-load menus `p`, those checks, and the one receipt inequality. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad


open _root_.Uniform2754.LightNumericBill (receiptCheck)

variable (base : Fin 28 → Fin 3 → ℕ → Menu) (cuts : Fin 28 → Thresholds)

theorem fittedTiles_cuts (t : Fin 28) : (fittedTiles base cuts t).cuts = cuts t := rfl

/-- The late rows of the fitted tile data from one `Check` per late load. -/
def lateRowsOfChecks (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid (cuts t) t) :
    LateRows (fittedTiles base cuts) :=
  lateOfFlight (data := fittedTiles base cuts) flight

theorem terminal_of_flights (p : Fin 3 → ℕ → Menu)
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid (cuts t) t)
    (room : receiptCheck (computedReceipt base cuts (lateRowsOfChecks base cuts flight) p) = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ 117578906000 :=
  terminal_of_computed base cuts (lateRowsOfChecks base cuts flight) p room

#print axioms terminal_of_flights
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

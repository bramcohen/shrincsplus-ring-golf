import Uniform2754LightWarmLateTerminal
import Uniform2754LightLateTestGrid

/-! UNTESTED. The warm flight checks and terminal from the remaining dot cubes. -/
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


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward.RoundedRates.Direct.Inverse.LeanBridge (binding)
open FittedLoad (Arrivals)
open _root_.Uniform2754.LightNumericBill (JointStrip TraceRows Strips)

open _root_.Uniform2754.LightNumericBill (receiptCheck dotCube lateOccupancy)

/-- UNTESTED. The dot cubes of stages three to five on the selected occupancy for every late trace setup, except `t = 19`, width
sixteen, stage three (that case is `warmFour20`). -/
def WarmDots : Prop :=
  ∀ (t : Fin 28) (i : Fin 3) (j : ℕ), 19 ≤ t.val → 3 ≤ j → j < 6 → ¬ (t = 19 ∧ i = 0 ∧ j = 3) →
    dotCube (traceSetup t (warmCuts t) i) j (lateOccupancy (traceSetup t (warmCuts t) i) j) = true

/-- UNTESTED. The dot cubes give the successor stage tests `WarmRest`, through `lateTest_of_dot`. -/
theorem warmRest_of_dots (h : WarmDots) : WarmRest :=
  fun t i n ht h3 h6 hx => lateTest_of_dot t (warmCuts t) i n h3 h6 (h t i n ht h3 h6 hx)

/-- UNTESTED. The late flight check of every late load from the remaining dot cubes alone. -/
theorem warmCheck_of_dots (h : WarmDots) (t : Fin 28) (ht : 19 ≤ t.val) : Reuse.Check grid (warmCuts t) t :=
  warmCheck_of_rest (warmRest_of_dots h) t ht

variable (base : Fin 28 → Fin 3 → ℕ → Menu)

/-- UNTESTED. The terminal from the remaining dot cubes, the receipt taken on exactly the rows `warmRestRows` of the same dependent proof. -/
theorem terminal_of_dots (p : Fin 3 → ℕ → Menu) (h : WarmDots)
    (room : receiptCheck (computedReceipt base warmCuts (warmRestRows base (warmRest_of_dots h)) p) = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ 117578906000 :=
  terminal_of_rest base p (warmRest_of_dots h) room

#print axioms warmCheck_of_dots
#print axioms terminal_of_dots
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

import Uniform2754LightWarmRemaining
import Uniform2754LightWarmReceipt
import Uniform2754LightComputedFlights

/-! UNTESTED. The warm terminal from the successor stage tests. -/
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

open _root_.Uniform2754.LightNumericBill (receiptCheck)

/-- UNTESTED. The successor stage tests three to five of the late warm trace setups, except the concrete case `t = 19`, width sixteen,
test three (`warmFour20`). -/
def WarmRest : Prop :=
  ∀ (t : Fin 28) (i : Fin 3) (n : ℕ), 19 ≤ t.val → 3 ≤ n → n < 6 → ¬ (t = 19 ∧ i = 0 ∧ n = 3) →
    (traceSetup t (warmCuts t) i).test n = true

variable (base : Fin 28 → Fin 3 → ℕ → Menu)

/-- UNTESTED. The late rows of the fitted tile data from the checks of `warmCheck_of_rest`. -/
def warmRestRows (h : WarmRest) : LateRows (fittedTiles base warmCuts) :=
  lateRowsOfChecks base warmCuts (fun t ht => warmCheck_of_rest h t ht)

/-- UNTESTED. `terminal_of_flights` at `warmCuts` with the checks of `warmCheck_of_rest`; the receipt is taken on exactly `warmRestRows`.
The `dutyPrice` and cap conclusion is unchanged. -/
theorem terminal_of_rest (p : Fin 3 → ℕ → Menu) (h : WarmRest)
    (room : receiptCheck (computedReceipt base warmCuts (warmRestRows base h) p) = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ 117578906000 :=
  terminal_of_flights base warmCuts p (fun t ht => warmCheck_of_rest h t ht) room

#print axioms terminal_of_rest
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

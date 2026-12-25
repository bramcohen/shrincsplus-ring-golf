import Uniform2752LightWarmRemaining
import Uniform2752LightWarmReceipt
import Uniform2752LightComputedFlights
import Uniform2752LightLoadReceipts

/-! UNTESTED (never built; no toolchain). Allowance-parametric form of the 2,753 module `Uniform2754LightWarmLateTerminal`: the allowance
`117578906000` is the argument `A`; proofs are the amine ones; allowance-free defs come from the imported `Uniform2754LightWarmLateTerminal`. Original note: UNTESTED. The warm terminal from the successor stage tests. -/
set_option autoImplicit false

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

open _root_.Uniform2754.LightNumericBill (receiptCheckAt)

variable (base : Fin 28 → Fin 3 → ℕ → Menu)

/-- UNTESTED. `terminal_of_flights_at (A := A)` at `warmCuts` with the checks of `warmCheck_of_rest`; the receipt is taken on exactly `warmRestRows`.
The `dutyPrice` and cap conclusion is unchanged. -/
theorem terminal_of_rest_at (A : ℕ) (p : Fin 3 → ℕ → Menu) (h : WarmRest)
    (room : receiptCheckAt (A := A) (computedReceipt base warmCuts (warmRestRows base h) p) = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A :=
  terminal_of_flights_at (A := A) base warmCuts p (fun t ht => warmCheck_of_rest h t ht) room

#print axioms terminal_of_rest_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources


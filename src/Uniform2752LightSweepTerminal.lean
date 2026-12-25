import Uniform2752LightComputedFlights
import Uniform2752LightSweepCheck
import Uniform2752LightLoadReceipts

/-! UNTESTED (never built; no toolchain). Allowance-parametric form of the 2,753 module `Uniform2754LightSweepTerminal`: the allowance
`117578906000` is the argument `A`; proofs are the amine ones; allowance-free defs come from the imported `Uniform2754LightSweepTerminal`. Original note: UNTESTED. The nine-load terminal from one shared sweep per width: `terminal_of_sweeps` is `terminal_of_flights` with
each late flight check `Reuse.Check grid (cuts t) t` given by `check_of_sweeps`, that is by
`sweepAux (traceSetup t (cuts t) i) 6 0 state0 = true` for the three widths. The inputs are the base menus, the cuts,
the three-load menus, these sweeps, and the one receipt inequality. -/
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
open _root_.Uniform2754.LightNumericBill (receiptCheckAt sweepAux)

variable (base : Fin 28 → Fin 3 → ℕ → Menu) (cuts : Fin 28 → Thresholds)

theorem terminal_of_sweeps_at (A : ℕ) (p : Fin 3 → ℕ → Menu)
    (sweeps : ∀ t : Fin 28, 19 ≤ t.val → ∀ i,
      sweepAux (traceSetup t (cuts t) i) 6 0 ((traceSetup t (cuts t) i).state 0) = true)
    (room : receiptCheckAt (A := A) (computedReceipt base cuts
      (lateRowsOfChecks base cuts (fun t ht => check_of_sweeps t (cuts t) (sweeps t ht))) p) = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A :=
  terminal_of_flights_at (A := A) base cuts p (fun t ht => check_of_sweeps t (cuts t) (sweeps t ht)) room

#print axioms terminal_of_sweeps_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources


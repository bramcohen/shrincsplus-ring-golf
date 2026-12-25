import Uniform2754LightTicketBudget
import Uniform2752LightSmallLoads

/-! UNTESTED (never built; no toolchain). Allowance-parametric form of the 2,753 module `Uniform2754LightTicketBudget`: the allowance
`117578906000` is the argument `A`; proofs are the amine ones; allowance-free defs come from the imported `Uniform2754LightTicketBudget`. Original note: UNTESTED. The exact same prefix counts supply storage, ticket
prices and the ceiling. At loads below three the invoice is zero. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open PhysicalSum.ChainRim.Temperature (Current)
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace TicketInputs

/-- The ceiling budget now depends only on the input data. No separate
per-ticket fractions, rounding receipts or load allowances are supplied. -/
theorem retained_at (allow : ℕ) {T : ℚ} (hA : (allow : ℚ) / 10^9 ≤ T) (now : Current) {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y) (A : Fin 28 → TicketInputs)
    (ok : ∀ t : Fin 28, 2 ≤ t.val → ∃ cuts Z, (A t).Valid t cuts Z)
    (budget : (∑ t : Fin 28, if 2 ≤ t.val then (A t).ceiling t else 0) ≤ allow) :
    (∑ i : Fin 26, retainedAt i) ≤ GridInvoice.charge grid K Y + T + 123/1000 := by
  refine retained_of_ceilings_from_two_at (A := allow) (hA := hA) now good
    (fun t => if 2 ≤ t.val then (A t).ceiling t else 0) ?_ budget
  intro t lo
  obtain ⟨cuts, Z, valid⟩ := ok t lo
  rw [if_pos lo]
  exact joined_le lo valid

#print axioms retained_at

open LeanBridge (binding)

end TicketInputs
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources


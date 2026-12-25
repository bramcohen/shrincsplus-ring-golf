import Uniform2752LightWarmSplit
import Uniform2752LightWarmRootRange
import Uniform2752LightLoadReceipts
import Uniform2752LightWarmReceipt

/-! UNTESTED (never built; no toolchain). Allowance-parametric form of the 2,753 module `Uniform2754LightWarmTails`: the allowance
`117578906000` is the argument `A`; proofs are the amine ones; allowance-free defs come from the imported `Uniform2754LightWarmTails`. Original note: UNTESTED. The concrete first stages leave only the successor checks. -/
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


open _root_.Uniform2754.LightNumericBill (receiptCheckAt)

theorem warmPass_of_tails (tails : WarmTails) : WarmPass :=
  warmPass_of_parts warmRoot_range tails

theorem terminal_of_tails_at (A : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu) (p : Fin 3 → ℕ → Menu)
    (tails : WarmTails)
    (room : receiptCheckAt (A := A)
      (computedReceipt base warmCuts (warmRows base (warmPass_of_tails tails)) p) = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A :=
  terminal_of_warm_at (A := A) base p (warmPass_of_tails tails) room

#print axioms terminal_of_tails_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources


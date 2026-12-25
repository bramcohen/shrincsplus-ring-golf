import Uniform2754LightBudgetSlices
import Uniform2752LightTerminalAt

/-! UNTESTED (never built; no toolchain). Allowance-parametric form of the 2,753 module `Uniform2754LightBudgetSlices`: the allowance
`117578906000` is the argument `A`; proofs are the amine ones; allowance-free defs come from the imported `Uniform2754LightBudgetSlices`. Original note: UNTESTED. Build the final comparison from independently checked load intervals. No proof needs to reduce the full range at once. -/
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


open _root_.Uniform2754.LightCost

theorem loadPlanCheckAt_iff_slice (A : ℕ) (cap : ℕ → ℕ) :
    loadPlanCheckAt (A := A) cap = true ↔ sliceCost cap 3 26 ≤ A := by
  rw [loadPlanCheckAt, decide_eq_true_eq, show (26 : ℕ) = 1+25 by decide,
    sliceCost_append cap 3 1 25]
  have shift : (fun j : ℕ => cap (3+j+1)) = (fun j => cap (3+1+j)) := by
    funext j
    exact congrArg cap (by omega)
  rw [shift, show sliceCost cap 3 1 = cap 3 by simp [sliceCost, _root_.Uniform2754.LightCost.sumTo]]
  exact Iff.rfl

#print axioms loadPlanCheckAt_iff_slice
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources


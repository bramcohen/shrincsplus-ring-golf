import Uniform2754LightFixedInputs
import Uniform2752LightNumericRows

/-! UNTESTED. Bridge from the Init-only fixed formulas of `LightFixedInputs` to the structural width, stage
rate and radix of the numeric bill. `fixedWidth_eq`, `fixedRate_eq` and `fixedRadix16_eq` identify them with
`Event.width`, `den (Event.width i) b` and `16 * radix b`, and `fixedInputs_eq` shows `billInputs` is the
`fixedInputs` with the weights, bases, hits and amounts of the load. No `sorry`. -/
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

open _root_.Uniform2754.LightNumericBill (fixedWidth fixedRadix16 fixedRate fixedInputs)

theorem fixedWidth_eq (i : Fin 3) : Event.width i = fixedWidth i := rfl

theorem fixedRate_eq (i : Fin 3) (b : ℕ) : den (Event.width i) b = fixedRate i b := rfl

theorem fixedRadix16_eq (b : ℕ) : 16 * radix b = fixedRadix16 b := rfl

theorem fixedInputs_eq (t : Fin 28) (F : FittedLoad) (hits : Fin 3 → ℕ → ℕ)
    (amount : ℕ → Fin 3 → ℕ) :
    billInputs t F hits amount =
      fixedInputs (fun i => billWeight t i.val) (fun i => F.base i 6) hits amount := rfl

#print axioms fixedInputs_eq
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

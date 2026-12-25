import Mathlib.Data.Rat.Floor
import Uniform2754ChainPhysicalInvoiceFit
set_option autoImplicit false

/- 2,752 version of Uniform2754ChainPhysicalInvoiceWarm. The 2,754 file proves `warmFit` for the batched targets
with warm 958.920, gap 50813/100, late ticks 1199570944 (2^-20 μG), deep 1012982/1000 and pool 62378397285/10^7.
Those are the 2,754 price sheet, so here they are arguments: `warmTargetsAt gap warm ticks`, and the arithmetic
facts (`warmRoom`, deep cap) are hypotheses to be discharged by `decide +kernel` on the 2,752 sheet's numbers.
`warmFitAt` is `fit` (Uniform2754ChainPhysicalInvoiceFit, main) specialised to those targets.
CAVEAT: `fit` itself bakes the constants 273258277/10^5 (deep cap) and 62378397285/10^7 (pool); this file
passes them through unchanged as hypotheses of the same shape, so a 2,752 sheet with other ledger constants needs
`fit`/`Small.Panel.allPagesFit` generalised first. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section

/-- The batched targets with the given gap, certified warm bound and late ticks. -/
def warmTargetsAt (gap warm : ℚ) (ticks : ℕ) : Prices exactRows :=
  { Prices.targets exactRows with
    gap := gap
    warm := warm
    late := (ticks:ℚ)/2^20 }

/-- Round a total upward to a thousandth of a μG. -/
def upperAt (p : Prices exactRows) : ℚ := (⌈p.total * 1000⌉ : ℚ) / 1000

theorem upperAt_ge (p : Prices exactRows) : p.total ≤ upperAt p := by
  unfold upperAt
  have h := Int.le_ceil (p.total * 1000)
  rw [le_div_iff₀ (by norm_num : (0:ℚ) < 1000)]
  exact h

theorem warmFitAt {gap warm : ℚ} {ticks : ℕ} {deep : ℚ}
    (h : Inputs (warmTargetsAt gap warm ticks))
    (bill : largeBill (during deepRate) ≤ deep / 10^6)
    (cap : deep ≤ 273258277/10^5)
    (pool : upperAt (warmTargetsAt gap warm ticks) + deep ≤ 62378397285/10^7) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain := by
  refine fit h bill cap ?_
  linarith only [upperAt_ge (warmTargetsAt gap warm ticks), pool]

#print axioms warmFitAt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

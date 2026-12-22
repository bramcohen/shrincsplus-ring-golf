import Uniform2754LightPriceForms
import Uniform2754LightSparseTable

/-! UNTESTED. The table digit does not depend on the split depth: `tableDigit_loop` writes it as the rounded quotient
`tableDigitLoop` of the Init `tableLoop` sum (`sparseTable_eq`), `tableDigit_depth` is the depth independence, and
`priceTile_last_loop` restates the high price tile with these depth-free digits, the numeric form of `priceTile`. No `sorry`. -/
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

/-- The depth-free table digit: the rounded quotient of the Init `tableLoop` sum. -/
def tableDigitLoop (i : Fin 3) (q : ℕ) (w : Window) (T : ℕ → ℕ) : ℕ :=
  (2^144 * tableLoop i q w T + vDen gridUnit q w (q-w.k-w.x) 0 - 1) / vDen gridUnit q w (q-w.k-w.x) 0

theorem tableDigit_loop (depth : ℕ) (i : Fin 3) (q : ℕ) (w : Window) (T : ℕ → ℕ) :
    tableDigit depth i q w T = tableDigitLoop i q w T := by
  unfold tableDigit tableDigitLoop
  rw [sparseTable_eq]

theorem tableDigit_depth (d d' : ℕ) (i : Fin 3) (q : ℕ) (w : Window) (T : ℕ → ℕ) :
    tableDigit d i q w T = tableDigit d' i q w T := by
  rw [tableDigit_loop, tableDigit_loop]

/-- `priceTile` for `F.last h` with the depth-free digits (`tableDigitLoop` over the direct tables). -/
theorem priceTile_last_loop (A : BankLoad) (t : Fin 28) (d : ℕ) (h : Bool) (price : Window → ℕ) (k x : ℕ) :
    A.priceTile t d (fun F => F.last h) price k x =
      windowTile (t.val+1) k x fun w =>
        decide (max (tableDigitLoop 0 (t.val+1) w (CellBounds.directTable (t.val+1) w
            (((A.cells (t.val+1) h 0).shared (t.val+1) h false).atRow (t.val+1) w)))
          (max (tableDigitLoop 1 (t.val+1) w (CellBounds.directTable (t.val+1) w
            (((A.cells (t.val+1) h 1).shared (t.val+1) h false).atRow (t.val+1) w)))
            (tableDigitLoop 2 (t.val+1) w (CellBounds.directTable (t.val+1) w
            (((A.cells (t.val+1) h 2).shared (t.val+1) h false).atRow (t.val+1) w)))) * 3999 ≤ price w) := by
  rw [priceTile_last_digits]
  simp only [tableDigit_loop]

#print axioms tableDigit_depth
#print axioms priceTile_last_loop
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

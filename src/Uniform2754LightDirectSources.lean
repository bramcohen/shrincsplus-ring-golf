import Uniform2754LightDirectCells
import Uniform2754LightSparseTable
import Uniform2754LightCellMirrors

/-! UNTESTED. Use short direct rows and sparse arrival words. Take
the maximum over the three widths before applying terminal scaling. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 2800000

namespace CellMirrors

def digit (M : CellMirrors) (depth : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) :=
  tableDigit depth i q w (CellBounds.directTable q w ((M.shared q inc fst).atRow q w))

def common (M : Fin 3 → CellMirrors) (depth q : ℕ) (inc fst : Bool) (w : Window) :=
  let f := fun i => (M i).digit depth i q inc fst w
  max (f 0) (max (f 1) (f 2))

theorem digit_le (M : Fin 3 → CellMirrors) (depth q : ℕ) (inc fst : Bool)
    (w : Window) (i : Fin 3) :
    (M i).digit depth i q inc fst w ≤ common M depth q inc fst w := by
  unfold common
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem first_direct (depth q : ℕ) (hq : q ≤ 28) (T : FeeTable) (M : Fin 3 → CellMirrors)
    (fees : FeeTableBound gridUnit q false T) (valid : ∀ i, (M i).Valid T i q false true) :
    FirstSource q (common M depth q false true) := by
  apply firstSource_of_digitRows
  intro i w _
  exact digitRows_of_tableDigit (depth := depth) (CellBounds.direct_bound hq fees ((valid i).window w))
    (digit_le M depth q false true w i)

theorem terminal_direct (depth q : ℕ) (hq : q ≤ 28) (T : Bool → FeeTable)
    (M : Bool → Fin 3 → CellMirrors) (fees : ∀ h, FeeTableBound gridUnit q h (T h))
    (valid : ∀ h i, (M h i).Valid (T h) i q h false) :
    TerminalSource q (fun h w => common (M h) depth q h false w * 3999) := by
  apply terminalSource_of_digitRows
  intro i h w _
  refine digitRows_of_tableDigit (depth := depth)
    (CellBounds.direct_bound hq (fees h) ((valid h i).window w)) ?_
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 3999)).2
    (Nat.mul_le_mul_right _ (digit_le (M h) depth q h false w i))

#print axioms first_direct
#print axioms terminal_direct
end CellMirrors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

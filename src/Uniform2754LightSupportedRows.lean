import Uniform2754LightSupportedJ
import Uniform2754LightFeeSources

/-! UNTESTED. The stored fee table in its supported form: the paired `tableJ` rows are evaluated through `supportedJ`,
which skips unreachable masks and zero weights before the fee lookup.  `supportedRowTable` equals `feeRowTable`
pointwise, so the first and terminal sources follow from the window check on the supported table loop.  Pure
rewriting with `supportedJ_eq`.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

def supportedRowTable (F : FeeTable) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (x : ℕ) : ℕ :=
  dotsUpper q w (x%(q+1)) (x/(q+1))
    (fun ii jj => supportedJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 0 ii jj +
      supportedJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 1 ii jj)
    (fun ii jj => supportedJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 2 ii jj +
      supportedJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 3 ii jj)

theorem supportedRowTable_eq (F : FeeTable) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) :
    supportedRowTable F i q inc fst w = feeRowTable F i q inc fst w := by
  funext x
  simp only [supportedRowTable, feeRowTable, supportedJ_eq]

theorem firstSource_of_supported (q : ℕ) (hq : q ≤ 28) (L : Window → ℕ) (F : FeeTable)
    (ok : FeeTableBound gridUnit q false F)
    (win : windowsAll q (fun w => decide (∀ i : Fin 3,
      2^144 * tableLoop i q w (supportedRowTable F i q false true w) ≤
        L w * vDen gridUnit q w (q-w.k-w.x) 0)) = true) :
    FirstSource q L := by
  refine firstSource_of_fees q hq L F ok ?_
  simpa only [supportedRowTable_eq] using win

#print axioms supportedRowTable_eq
#print axioms firstSource_of_supported
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

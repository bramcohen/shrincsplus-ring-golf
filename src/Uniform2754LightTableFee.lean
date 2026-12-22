import Uniform2754LightTariffTable
import Uniform2754LightFeeTable

/-! UNTESTED. The `TableBound` certificate of the tariff from a fee table: the paired near sums of `tableBound_of_dots`
are bounded pointwise by `tableJ` (`triangleJ_le_table`), so a fee table `F` with `FeeTableBound` certifies the stored
table `T` as soon as `T` dominates the two cold dots against the paired `tableJ` rows.  Pure composition of
`tableBound_of_dots` and `triangleJ_le_table`.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

theorem tableBound_of_feeTable (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (T : ℕ → ℕ)
    (hq : q ≤ 28) (F : FeeTable) (ok : FeeTableBound gridUnit q inc F)
    (rows : ∀ x < (q+1)^2, w.k+w.x+x%(q+1)+x/(q+1) ≤ q → digitArrival i q w x ≠ 0 →
      dotsUpper q w (x%(q+1)) (x/(q+1))
        (fun ii jj => tableJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 0 ii jj +
          tableJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 1 ii jj)
        (fun ii jj => tableJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 2 ii jj +
          tableJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1)) 3 ii jj) ≤ T x) :
    TableBound i q inc fst w T := by
  refine tableBound_of_dots i q inc fst w T hq
    (fun E L ii jj => tableJ F i q inc fst (nearWindow w) E L 0 ii jj +
      tableJ F i q inc fst (nearWindow w) E L 1 ii jj)
    (fun E L ii jj => tableJ F i q inc fst (nearWindow w) E L 2 ii jj +
      tableJ F i q inc fst (nearWindow w) E L 3 ii jj) ?_ ?_ rows
  · intro E L act ii jj ha fit
    have act' : (WideFinal.advance (nearWindow w) E L).k ≤ q := by
      show w.k+E+L ≤ q
      omega
    have fit' : ii+jj+(nearWindow w).x ≤ q-(WideFinal.advance (nearWindow w) E L).k := fit
    exact Nat.add_le_add
      (triangleJ_le_table gridUnit i q inc fst F ok (nearWindow w) E L 0 ii jj act' ha fit')
      (triangleJ_le_table gridUnit i q inc fst F ok (nearWindow w) E L 1 ii jj act' ha fit')
  · intro E L act ii jj ha fit
    have act' : (WideFinal.advance (nearWindow w) E L).k ≤ q := by
      show w.k+E+L ≤ q
      omega
    have fit' : ii+jj+(nearWindow w).x ≤ q-(WideFinal.advance (nearWindow w) E L).k := fit
    exact Nat.add_le_add
      (triangleJ_le_table gridUnit i q inc fst F ok (nearWindow w) E L 2 ii jj act' ha fit')
      (triangleJ_le_table gridUnit i q inc fst F ok (nearWindow w) E L 3 ii jj act' ha fit')

#print axioms tableBound_of_feeTable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

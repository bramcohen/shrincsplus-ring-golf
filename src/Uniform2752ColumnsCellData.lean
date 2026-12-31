import Uniform2752FinalPProductScalarAllV2
import Uniform2752FinalPProductAssemblyV
import Uniform2752ColumnsScalarCell
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Columns
open Short2755.Primary.RootGame.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def chosen (k : Fin 3) (i : Fin 28) : Prop :=
 (k.val = 0 ∧ 8 ≤ i.val ∧ i.val ≤ 26) ∨ (k.val = 1 ∧ 11 ≤ i.val ∧ i.val ≤ 24)
theorem chosen_not_aligned {k : Fin 3} {i : Fin 28} (h : chosen k i) : (k, i) ∉ alignedCells := by
 rw [not_mem_alignedCells_iff]; unfold isProductCell; unfold chosen at h; omega
def RootCostV (k : Fin 3) (i : Fin 28) : Prop :=
 ∀ j : Fin (i.val + 1), j.val < 8 → ∀ r, r ≤ 48 →
   Reentry.fee1 (nuLawProd k (i.val + 1) (j.val + 1))
    (Reentry.ZProd k (i.val + 1)) (Reentry.Th (CellCommon.t16Of k) r) ≤
    Load.unitCap k * (CellCommon.scRoot (Event.width k) (i.val + 1) j *
     productPage k i 0 (CellCommon.rsRoot j) r)
def productCellDataVV2 (k : Fin 3) (i : Fin 28) (h : (k, i) ∉ alignedCells) (rc : RootCostV k i) :
    Reentry.CellDataV k i :=
 (productCellTableV2 k i h).toV (hfeeAt_prod k i) rc
def columnsD (rc : ∀ k i, chosen k i → RootCostV k i) :
    ∀ k i, (k, i) ∉ (∅ : Set (Fin 3 × Fin 28)) → Reentry.CellDataV k i := fun k i _ =>
 if h : chosen k i then productCellDataVV2 k i (chosen_not_aligned h) (rc k i h)
 else (Reentry.ScalarCell.scalarCell k i).toV
def columnsD3 (tgt : Fin 3 → Fin 28 → ℚ × ℚ × ℚ)
    (hT : ∀ k i, chosen k i →
      Reentry.ScalarCell.TBounds k i (tgt k i).1 (tgt k i).2.1 (tgt k i).2.2) :
    ∀ k i, (k, i) ∉ (∅ : Set (Fin 3 × Fin 28)) → Reentry.CellDataV k i := fun k i _ =>
 if h : chosen k i then
  (Reentry.ScalarCell.threeLaneCell k i (tgt k i).1 (tgt k i).2.1 (tgt k i).2.2 (hT k i h)).toV
 else (Reentry.ScalarCell.scalarCell k i).toV
#print axioms productCellDataVV2
#print axioms columnsD3
#print axioms columnsD
end
end Uniform2754.ChainDetailed.Product.Columns

import Uniform2752FinalPProductScalarAllV2
import Uniform2752FinalPProductAssemblyV
import Uniform2752ColumnsScalarCell
/-!
# Columns' cell data at every cell (A = ∅), against the checked pages

`chosen k i`: the 33 retained Product cells (width 16 at loads 9..27, width 32 at loads 12..25).
`RootCostV k i`: Columns §3's root comparison against the cell's checked page `productPage k i`
(`j.val < 8`, `r ≤ 48`), OPEN; no Model, no physical page, no guard premise.
`columnsD rc`: `productCellDataVV2` on the chosen cells, `(scalarCell k i).toV` (Columns §2, no
open input) on the other 51.
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Columns
open Short2755.Primary.RootGame.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The 33 retained Product cells. -/
def chosen (k : Fin 3) (i : Fin 28) : Prop :=
  (k.val = 0 ∧ 8 ≤ i.val ∧ i.val ≤ 26) ∨ (k.val = 1 ∧ 11 ≤ i.val ∧ i.val ≤ 24)

theorem chosen_not_aligned {k : Fin 3} {i : Fin 28} (h : chosen k i) : (k, i) ∉ alignedCells := by
  rw [not_mem_alignedCells_iff]; unfold isProductCell; unfold chosen at h; omega

/-- Columns §3's open input at a Product cell, against the checked page `productPage k i`
    (the cell's `V<q>_<u>`): the root comparison. -/
def RootCostV (k : Fin 3) (i : Fin 28) : Prop :=
  ∀ j : Fin (i.val + 1), j.val < 8 → ∀ r, r ≤ 48 →
    Reentry.fee1 (nuLawProd k (i.val + 1) (j.val + 1))
      (Reentry.ZProd k (i.val + 1)) (Reentry.Th (CellCommon.t16Of k) r) ≤
      Load.unitCap k * (CellCommon.scRoot (Event.width k) (i.val + 1) j *
        productPage k i 0 (CellCommon.rsRoot j) r)

/-- A Product cell as `CellDataV`: the version-2 table, `hfeeAt_prod`, and `rootCostV`. -/
def productCellDataVV2 (k : Fin 3) (i : Fin 28) (h : (k, i) ∉ alignedCells) (rc : RootCostV k i) :
    Reentry.CellDataV k i :=
  (productCellTableV2 k i h).toV (hfeeAt_prod k i) rc

/-- Columns' cell data with A = ∅. -/
def columnsD (rc : ∀ k i, chosen k i → RootCostV k i) :
    ∀ k i, (k, i) ∉ (∅ : Set (Fin 3 × Fin 28)) → Reentry.CellDataV k i := fun k i _ =>
  if h : chosen k i then productCellDataVV2 k i (chosen_not_aligned h) (rc k i h)
  else (Reentry.ScalarCell.scalarCell k i).toV

/-- **Columns' cell data with three-lane Product cells** (A = ∅): on the 33 chosen cells the
three-lane cell at the targets `tgt k i = (m, H₂, f)` with its `TBounds` (the 99 statements);
the scalar cell elsewhere. No V, no Model. -/
def columnsD3 (tgt : Fin 3 → Fin 28 → ℚ × ℚ × ℚ)
    (hT : ∀ k i, chosen k i →
      Reentry.ScalarCell.TBounds k i (tgt k i).1 (tgt k i).2.1 (tgt k i).2.2) :
    ∀ k i, (k, i) ∉ (∅ : Set (Fin 3 × Fin 28)) → Reentry.CellDataV k i := fun k i _ =>
  if h : chosen k i then
    (Reentry.ScalarCell.threeLaneCell k i (tgt k i).1 (tgt k i).2.1 (tgt k i).2.2 (hT k i h)).toV
  else (Reentry.ScalarCell.scalarCell k i).toV

end
end Uniform2754.ChainDetailed.Product.Columns

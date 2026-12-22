import Uniform2754LightFirstLoop
import Uniform2754LightPaidTile

/-! UNTESTED. `paidTile` on the stored load `(A.load t).inputs t` with the depth-free digits: its `first` field is
`CellMirrors.common (A.cells q false) d q false true` (`load_first`, `rfl`), so the tile compares the cache with the
maximum of the three `tableDigitLoop` values wherever a count is nonzero. Together with `firstPriceTile_loop` and
`priceTile_last_loop` all three source tiles are now numeric and free of the split depth. No `sorry`. -/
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

theorem load_first (A : BankLoad) (t : Fin 28) (d : ℕ) :
    ((({ A with depth := d } : BankLoad).load t).inputs t).first =
      fun w => CellMirrors.common (A.cells (t.val+1) false) d (t.val+1) false true w := rfl

/-- The paid tile of the stored load with the depth-free digits: wherever some width has a nonzero count the cache must
cover the maximum of the three `tableDigitLoop` values. -/
theorem paidTile_loop (A : BankLoad) (t : Fin 28) (d : ℕ) (cache : Window → ℕ) (k x : ℕ) :
    ((({ A with depth := d } : BankLoad).load t).inputs t).paidTile (t.val+1) cache k x =
      (List.range (t.val+1-k-x+1)).all fun y =>
      (List.range (t.val+1-k-x-y+1)).all fun z =>
      (List.range (min x 1+1)).all fun a =>
      (List.range (min y 1+1)).all fun b =>
      (List.range (min z 1+1)).all fun c =>
        let w : Window := ⟨k,x,y,z,a,b,c⟩
        if ∀ i, ((({ A with depth := d } : BankLoad).load t).inputs t).firstCountAt i w = 0 then true
        else decide (max (tableDigitLoop 0 (t.val+1) w (CellBounds.directTable (t.val+1) w
            (((A.cells (t.val+1) false 0).shared (t.val+1) false true).atRow (t.val+1) w)))
          (max (tableDigitLoop 1 (t.val+1) w (CellBounds.directTable (t.val+1) w
            (((A.cells (t.val+1) false 1).shared (t.val+1) false true).atRow (t.val+1) w)))
            (tableDigitLoop 2 (t.val+1) w (CellBounds.directTable (t.val+1) w
            (((A.cells (t.val+1) false 2).shared (t.val+1) false true).atRow (t.val+1) w))))
          ≤ cache w) := by
  unfold TicketInputs.paidTile
  simp only [load_first, CellMirrors.common, CellMirrors.digit, tableDigit_loop]

#print axioms paidTile_loop
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

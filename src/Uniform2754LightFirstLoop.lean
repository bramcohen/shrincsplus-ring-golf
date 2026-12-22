import Uniform2754LightDigitLoop

/-! UNTESTED. `firstPriceTile` with the depth-free digits of `tableDigitLoop`: the dense first-price tile as nested
loops over windows, each compared through the maximum of the three table digits at `Duty.start`. The split depth
no longer appears. No `sorry`. -/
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

/-- The dense first-price tile with the depth-free digits: the maximum of the three `tableDigitLoop` values at
`Duty.start` of each window. -/
theorem firstPriceTile_loop (A : BankLoad) (t : Fin 28) (d : ℕ) (cache : Window → ℕ) (k x : ℕ) :
    A.firstPriceTile t d cache k x =
      (List.range (t.val+1-k-x+1)).all fun y =>
      (List.range (t.val+1-k-x-y+1)).all fun z =>
      (List.range (min x 1+1)).all fun a =>
      (List.range (min y 1+1)).all fun b =>
      (List.range (min z 1+1)).all fun c =>
        decide (max (tableDigitLoop 0 (t.val+1) (Paired.Duty.start ⟨⟨k,x,y,z⟩,a,b,c⟩)
            (CellBounds.directTable (t.val+1) (Paired.Duty.start ⟨⟨k,x,y,z⟩,a,b,c⟩)
              (((A.cells (t.val+1) false 0).shared (t.val+1) false true).atRow (t.val+1)
                (Paired.Duty.start ⟨⟨k,x,y,z⟩,a,b,c⟩))))
          (max (tableDigitLoop 1 (t.val+1) (Paired.Duty.start ⟨⟨k,x,y,z⟩,a,b,c⟩)
            (CellBounds.directTable (t.val+1) (Paired.Duty.start ⟨⟨k,x,y,z⟩,a,b,c⟩)
              (((A.cells (t.val+1) false 1).shared (t.val+1) false true).atRow (t.val+1)
                (Paired.Duty.start ⟨⟨k,x,y,z⟩,a,b,c⟩))))
            (tableDigitLoop 2 (t.val+1) (Paired.Duty.start ⟨⟨k,x,y,z⟩,a,b,c⟩)
            (CellBounds.directTable (t.val+1) (Paired.Duty.start ⟨⟨k,x,y,z⟩,a,b,c⟩)
              (((A.cells (t.val+1) false 2).shared (t.val+1) false true).atRow (t.val+1)
                (Paired.Duty.start ⟨⟨k,x,y,z⟩,a,b,c⟩)))))
          ≤ cache ⟨k,x,y,z,a,b,c⟩ + 0) := by
  rw [firstPriceTile_common]
  simp only [CellMirrors.common, CellMirrors.digit, tableDigit_loop]

#print axioms firstPriceTile_loop
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

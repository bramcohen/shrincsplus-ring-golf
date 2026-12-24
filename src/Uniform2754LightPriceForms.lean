import Uniform2754LightSourceDepth
import Uniform2754LightDirectSources

/-! UNTESTED. The two source price tiles restated through the table digits they are made of. `priceTile_last` and
`firstPriceTile_common` show that `priceTile` for `F.last h` and `firstPriceTile` only read `CellMirrors.common` of the cell
mirrors `A.cells` (the stored load minus its wrapper); `priceTile_last_digits` expands `common` into the maximum of the three
`tableDigit` values of the direct tables. Each is `rfl` from the definitions, so later Init-only rewrites of the digits plug in
here. No `sorry`. -/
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

open CellMirrors in
theorem priceTile_last (A : BankLoad) (t : Fin 28) (d : ℕ) (h : Bool) (price : Window → ℕ) (k x : ℕ) :
    A.priceTile t d (fun F => F.last h) price k x =
      windowTile (t.val+1) k x fun w =>
        decide (CellMirrors.common (A.cells (t.val+1) h) d (t.val+1) h false w * 3999 ≤ price w) := by
  unfold priceTile
  rfl

open CellMirrors in
theorem priceTile_last_digits (A : BankLoad) (t : Fin 28) (d : ℕ) (h : Bool) (price : Window → ℕ) (k x : ℕ) :
    A.priceTile t d (fun F => F.last h) price k x =
      windowTile (t.val+1) k x fun w =>
        decide (max (tableDigit d 0 (t.val+1) w (CellBounds.directTable (t.val+1) w
            (((A.cells (t.val+1) h 0).shared (t.val+1) h false).atRow (t.val+1) w)))
          (max (tableDigit d 1 (t.val+1) w (CellBounds.directTable (t.val+1) w
            (((A.cells (t.val+1) h 1).shared (t.val+1) h false).atRow (t.val+1) w)))
            (tableDigit d 2 (t.val+1) w (CellBounds.directTable (t.val+1) w
            (((A.cells (t.val+1) h 2).shared (t.val+1) h false).atRow (t.val+1) w)))) * 3999 ≤ price w) := by
  rw [priceTile_last]
  rfl

open CellMirrors in
theorem firstPriceTile_common (A : BankLoad) (t : Fin 28) (d : ℕ) (cache : Window → ℕ) (k x : ℕ) :
    A.firstPriceTile t d cache k x =
      (List.range (t.val+1-k-x+1)).all fun y =>
      (List.range (t.val+1-k-x-y+1)).all fun z =>
      (List.range (min x 1+1)).all fun a =>
      (List.range (min y 1+1)).all fun b =>
      (List.range (min z 1+1)).all fun c =>
        decide (CellMirrors.common (A.cells (t.val+1) false) d (t.val+1) false true
          (Paired.Duty.start ⟨⟨k,x,y,z⟩,a,b,c⟩) ≤ cache ⟨k,x,y,z,a,b,c⟩ + 0) := by
  unfold firstPriceTile
  rfl

#print axioms priceTile_last_digits
#print axioms firstPriceTile_common
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

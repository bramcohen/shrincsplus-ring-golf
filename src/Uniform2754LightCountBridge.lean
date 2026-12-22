import Uniform2754LightCountBill
import Uniform2754LightPairedTile
import Uniform2754LightPairedFold

/-! UNTESTED. The table views fix the two outer indices and drop exactly the fields discarded by the projections. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def countView (T : WeightTable) (k x : ℕ) : _root_.Uniform2754.LightCountBill.Counts :=
  fun y z c d => T ⟨k,x,y,z,0,c,d⟩

def priceView (W : WeightTable) (k x : ℕ) : _root_.Uniform2754.LightCountBill.Prices :=
  fun y a c => W ⟨k,x,y,0,a,c,0⟩

theorem countPass_eq (u b q : ℕ) (T W : WeightTable) (w : Window) :
    _root_.Uniform2754.LightCountBill.pass (den u b) (16*radix b) q w.k w.x w.y w.tx w.ty
      (countView T w.k w.x w.y w.z w.ty w.tz) (priceView W w.k w.x) =
      pairedPass u b q T W w := by
  rw [← foldedPass_eq]
  rfl

theorem countTile_eq (u b q : ℕ) (p : Menu) (T : WeightTable) (W : Bool → WeightTable)
    (row : ℕ → ℕ) (k x : ℕ) :
    _root_.Uniform2754.LightCountBill.tile (den u b) (16*radix b) q
      (1000 * advanceUnit u b q 1) k x p (countView T k x) (fun h => priceView (W h) k x) row =
      pairedCapTile u b q p T W row k x := by
  simp only [pairedCapTile, ← foldedPass_eq]
  rfl

#print axioms countTile_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

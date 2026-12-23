import Uniform2754LightThreeInner
import Uniform2754LightSparseFold
import Uniform2754LightWindowTile

/-! UNTESTED. The load-three inner row check with the division-free sparse pass. `foldedInnerRow` is
`threeInnerRow` with `foldedSparse` in place of `sparsePass`; `foldedInnerRow_eq` shows they are equal, and
`foldedInnerRow_tile` / `foldedInnerRow_slice` transfer the window tile and slice checks. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def foldedInnerRow (u b : ℕ) (p next : Menu) (w : Window) :=
  decide (∀ h : Bool, 999 * FitMenu.foldedSparse u b 3 next h true w ≤
    1000 * budget u b 3 p h w)

theorem foldedInnerRow_eq (u b : ℕ) (p next : Menu) :
    foldedInnerRow u b p next = threeInnerRow u b p next := by
  funext w
  simp only [foldedInnerRow, threeInnerRow, FitMenu.foldedSparse_eq]

theorem foldedInnerRow_tile (u b : ℕ) (p next : Menu) (k x : ℕ) :
    windowTile 3 k x (foldedInnerRow u b p next) = windowTile 3 k x (threeInnerRow u b p next) := by
  rw [foldedInnerRow_eq]

theorem foldedInnerRow_slice (u b : ℕ) (p next : Menu) (k : ℕ) :
    windowSlice 3 k (foldedInnerRow u b p next) = windowSlice 3 k (threeInnerRow u b p next) := by
  rw [foldedInnerRow_eq]

#print axioms foldedInnerRow_eq
#print axioms foldedInnerRow_tile
#print axioms foldedInnerRow_slice
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

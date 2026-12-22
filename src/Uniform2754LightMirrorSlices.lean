import Uniform2754LightCellMirrors
import Uniform2754LightCheckedSplit

/-! UNTESTED. Separate the Boolean checks by width, flag and k.
Each check traverses the arrival word once. Mirror correctness is
proved once for the entire family of windows. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section

def mirrorSlice (depth : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool)
    (M : CellMirrors) (L : Window → ℕ) (wit : Window → ℕ → RowWitness) (k : ℕ) : Bool :=
  windowSlice q k fun w =>
    checkSplitWindow depth i q w (L w) (wit w) ((M.shared q inc fst).atRow q w)

theorem digitRows_of_mirrorSlices {depth : ℕ} {i : Fin 3} {q : ℕ} {inc fst : Bool}
    {M : CellMirrors} {T : FeeTable} {L : Window → ℕ} {wit : Window → ℕ → RowWitness}
    (hq : q ≤ 28) (fees : FeeTableBound gridUnit q inc T)
    (valid : M.Valid T i q inc fst)
    (slices : ∀ k ≤ q, mirrorSlice depth i q inc fst M L wit k = true)
    (w : Window) (hw : domain q w) : DigitRows i q inc fst w (L w) := by
  have fit : w.k+w.x+w.y+w.z ≤ q := hw.1
  unfold mirrorSlice at slices
  exact digitRows_of_checkedWindow hq fees (valid.window w)
    (checkWitnessWindow_of_split (show w.k+w.x ≤ q by omega) (windowSlice_sound slices w hw))

#print axioms digitRows_of_mirrorSlices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

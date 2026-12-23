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

/-- Use the packed terminal check directly as the source premise for
the six-stage chain. Each flag has its own fee table. -/
theorem terminalSource_of_mirrorSlices (depth q : ℕ) (hq : q ≤ 28)
    (L : Bool → Window → ℕ) (T : Bool → FeeTable)
    (M : Fin 3 → Bool → CellMirrors) (wit : Fin 3 → Bool → Window → ℕ → RowWitness)
    (fees : ∀ h, FeeTableBound gridUnit q h (T h))
    (valid : ∀ i h, (M i h).Valid (T h) i q h false)
    (slices : ∀ i h, ∀ k ≤ q,
      mirrorSlice depth i q h false (M i h) (fun w => L h w / 3999) (wit i h) k = true) :
    TerminalSource q L :=
  terminalSource_of_digitRows q L fun i h =>
    digitRows_of_mirrorSlices hq (fees h) (valid i h) (slices i h)

#print axioms terminalSource_of_mirrorSlices

/-- First payments use the same slice check with no terminal scaling
and no incoming flag. This supplies the source used by firstTicket_record. -/
theorem firstSource_of_mirrorSlices (depth q : ℕ) (hq : q ≤ 28)
    (L : Window → ℕ) (T : FeeTable) (M : Fin 3 → CellMirrors)
    (wit : Fin 3 → Window → ℕ → RowWitness)
    (fees : FeeTableBound gridUnit q false T)
    (valid : ∀ i, (M i).Valid T i q false true)
    (slices : ∀ i, ∀ k ≤ q, mirrorSlice depth i q false true (M i) L (wit i) k = true) :
    FirstSource q L :=
  firstSource_of_digitRows q L fun i =>
    digitRows_of_mirrorSlices hq fees (valid i) (slices i)

#print axioms firstSource_of_mirrorSlices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

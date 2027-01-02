import Uniform2754IncompleteD1CellCheckHat
import Uniform2754IncompleteD1InputsOne

/-! A timing demo, not part of the chain: one `CellCheckHat` at made-up moment
majorants (every moment `2^-1000`), closed by `decide +kernel`. The cell is
load 4, date 11, tier 0 (`cells 3 10 0 = 16`). The schedule selects no forest
count, so the whole bill goes to the area route; the area word is the largest
the cell's allowance permits. The marker words are zero (vacuous here,
`markerWords_noForest`) and the area words are made up (`1`); their
soundness is not claimed, so the demo builds the check, not `Sound`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 100000
set_option Elab.async false
namespace Stem.D1
set_option exponentiation.threshold 4096

def demoHat : Fin 44 → Fin 3 → Fin 28 → ℕ → ℚ≥0 := fun _ _ _ _ => 1/2^1000

def demoSchedule : Schedule :=
  ⟨fun _ => false, fun _ _ _ => 0, fun _ => 0, fun _ => 1, fun _ => 1, fun _ _ => 1⟩

theorem demoFit : Fits demoSchedule (fun _ _ => 0) 4 11 (Layout.minAge 0 11) := by
  decide +kernel

theorem demoForest : _root_.Uniform2754.D1.Packed.inputsOne (demoHat 10 0 3)
    (multiplier 3 0 * 2^192) 4
    (fun c => byCountHat demoSchedule (fun _ _ => 0) (demoHat 10 0 3) (fun _ _ => 0) 4 11
      (Layout.minAge 0 11) c * 2^252) 3 (2^1056-1) 0 = true := by
  decide +kernel

theorem demoArea : areaTotalHat demoSchedule (demoHat 10 0 3) (fun _ => 1) 4 11 (Layout.minAge 0 11) *
    multiplier 3 0 * 2^444 ≤ ((16 * 2^444 / 10^8 : ℕ) : ℚ≥0) := by
  decide +kernel

theorem demoFits : (_root_.Uniform2754.D1.Packed.loop 3 (2^1056-1) 0
    _root_.Uniform2754.D1.Packed.zero + 16 * 2^444 / 10^8) * 10^8 ≤
      _root_.Uniform2754.D1.cells 3 10 0 * 2^444 := by
  decide +kernel

def demoCheck : CellCheckHat demoHat 3 10 0 where
  schedule := demoSchedule
  pick := fun _ _ => 0
  marker := fun _ _ => 0
  areaDot := fun _ => 1
  momentsWord := 2^1056-1
  termsWord := 0
  areaWord := 16 * 2^444 / 10^8
  fit := demoFit
  forest := _root_.Uniform2754.D1.Packed.inputsOne_sound demoForest
  area := demoArea
  fits := demoFits

theorem demoMarkers : MarkerWords demoSchedule (fun _ _ => 0) 4 11 (Layout.minAge 0 11) :=
  markerWords_noForest (fun _ => rfl) _ _ _ _

end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

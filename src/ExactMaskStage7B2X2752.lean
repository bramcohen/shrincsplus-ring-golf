import ExactMaskStage7B3X2752
namespace Alias29.PairLite.Tape.P1.TrialSeven
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxRecDepth 96000
set_option maxHeartbeats 650000000
set_option exponentiation.threshold 1200000
set_option Elab.async false

def input2 := joinedStep 16 2 7 8 after3
def s2 : Compact.Sheet := (eval% Compact.build 16 2 7 8 after3)
def out2 := Compact.output 2 s2
def after2 := fromSheet 7 2 z2 input2 s2

theorem w2 : wideOK 7 input2 out2 = true := by decide +kernel
#print axioms w2
theorem r2_0 : rowsOK z2 input2 out2 0 51 = true := by decide +kernel
#print axioms r2_0
theorem r2_51 : rowsOK z2 input2 out2 51 81 = true := by decide +kernel
#print axioms r2_51

theorem below2 : Below (play chainPlan 7 8 9) after2 :=
  sheetStep (q := 7) (D := 8) (n := 8) (z := z2) (K := chainPlan)
    (B := after3) (S := s2) rfl below3 w2
    (rowsOK_join r2_0 r2_51)
#print axioms below2
end Alias29.PairLite.Tape.P1.TrialSeven

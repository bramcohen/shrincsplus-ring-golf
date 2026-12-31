import ExactMaskStage7B6X2752
namespace Alias29.PairLite.Tape.P1.TrialSeven
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxRecDepth 96000
set_option maxHeartbeats 650000000
set_option exponentiation.threshold 1200000
set_option Elab.async false

def input5 := joinedStep 16 5 7 8 after6
def s5 : Compact.Sheet := (eval% Compact.build 16 5 7 8 after6)
def out5 := Compact.output 5 s5
def after5 := fromSheet 7 5 z5 input5 s5

theorem w5 : wideOK 7 input5 out5 = true := by decide +kernel
#print axioms w5
theorem r5_0 : rowsOK z5 input5 out5 0 3 = true := by decide +kernel
#print axioms r5_0
theorem r5_3 : rowsOK z5 input5 out5 3 9 = true := by decide +kernel
#print axioms r5_3
theorem r5_9 : rowsOK z5 input5 out5 9 12 = true := by decide +kernel
#print axioms r5_9
theorem r5_12 : rowsOK z5 input5 out5 12 19 = true := by decide +kernel
#print axioms r5_12
theorem r5_19 : rowsOK z5 input5 out5 19 29 = true := by decide +kernel
#print axioms r5_19
theorem r5_29 : rowsOK z5 input5 out5 29 39 = true := by decide +kernel
#print axioms r5_29
theorem r5_39 : rowsOK z5 input5 out5 39 49 = true := by decide +kernel
#print axioms r5_39
theorem r5_49 : rowsOK z5 input5 out5 49 81 = true := by decide +kernel
#print axioms r5_49

theorem below5 : Below (play chainPlan 7 8 6) after5 :=
  sheetStep (q := 7) (D := 8) (n := 5) (z := z5) (K := chainPlan)
    (B := after6) (S := s5) rfl below6 w5
    (rowsOK_join (rowsOK_join (rowsOK_join (rowsOK_join (rowsOK_join (rowsOK_join (rowsOK_join r5_0 r5_3) r5_9) r5_12) r5_19) r5_29) r5_39) r5_49)
#print axioms below5
end Alias29.PairLite.Tape.P1.TrialSeven

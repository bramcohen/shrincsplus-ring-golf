import ExactMaskStage7B5X2752
namespace Alias29.PairLite.Tape.P1.TrialSeven
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxRecDepth 96000
set_option maxHeartbeats 650000000
set_option exponentiation.threshold 1200000
set_option Elab.async false

def input4 := joinedStep 16 4 7 8 after5
def s4 : Compact.Sheet := (eval% Compact.build 16 4 7 8 after5)
def out4 := Compact.output 4 s4
def after4 := fromSheet 7 4 z4 input4 s4

theorem w4 : wideOK 7 input4 out4 = true := by decide +kernel
#print axioms w4
theorem r4_0 : rowsOK z4 input4 out4 0 4 = true := by decide +kernel
#print axioms r4_0
theorem r4_4 : rowsOK z4 input4 out4 4 10 = true := by decide +kernel
#print axioms r4_4
theorem r4_10 : rowsOK z4 input4 out4 10 14 = true := by decide +kernel
#print axioms r4_10
theorem r4_14 : rowsOK z4 input4 out4 14 22 = true := by decide +kernel
#print axioms r4_14
theorem r4_22 : rowsOK z4 input4 out4 22 36 = true := by decide +kernel
#print axioms r4_22
theorem r4_36 : rowsOK z4 input4 out4 36 41 = true := by decide +kernel
#print axioms r4_36
theorem r4_41 : rowsOK z4 input4 out4 41 55 = true := by decide +kernel
#print axioms r4_41
theorem r4_55 : rowsOK z4 input4 out4 55 81 = true := by decide +kernel
#print axioms r4_55

theorem below4 : Below (play chainPlan 7 8 7) after4 :=
  sheetStep (q := 7) (D := 8) (n := 6) (z := z4) (K := chainPlan)
    (B := after5) (S := s4) rfl below5 w4
    (rowsOK_join (rowsOK_join (rowsOK_join (rowsOK_join (rowsOK_join (rowsOK_join (rowsOK_join r4_0 r4_4) r4_10) r4_14) r4_22) r4_36) r4_41) r4_55)
#print axioms below4
end Alias29.PairLite.Tape.P1.TrialSeven

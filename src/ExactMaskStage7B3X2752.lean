import ExactMaskStage7B4X2752
namespace Alias29.PairLite.Tape.P1.TrialSeven
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxRecDepth 96000
set_option maxHeartbeats 650000000
set_option exponentiation.threshold 1200000
set_option Elab.async false

def input3 := joinedStep 16 3 7 8 after4
def s3 : Compact.Sheet := (eval% Compact.build 16 3 7 8 after4)
def out3 := Compact.output 3 s3
def after3 := fromSheet 7 3 z3 input3 s3

theorem w3 : wideOK 7 input3 out3 = true := by decide +kernel
#print axioms w3
theorem r3_0 : rowsOK z3 input3 out3 0 6 = true := by decide +kernel
#print axioms r3_0
theorem r3_6 : rowsOK z3 input3 out3 6 13 = true := by decide +kernel
#print axioms r3_6
theorem r3_13 : rowsOK z3 input3 out3 13 22 = true := by decide +kernel
#print axioms r3_13
theorem r3_22 : rowsOK z3 input3 out3 22 37 = true := by decide +kernel
#print axioms r3_22
theorem r3_37 : rowsOK z3 input3 out3 37 47 = true := by decide +kernel
#print axioms r3_37
theorem r3_47 : rowsOK z3 input3 out3 47 72 = true := by decide +kernel
#print axioms r3_47
theorem r3_72 : rowsOK z3 input3 out3 72 81 = true := by decide +kernel
#print axioms r3_72

theorem below3 : Below (play chainPlan 7 8 8) after3 :=
  sheetStep (q := 7) (D := 8) (n := 7) (z := z3) (K := chainPlan)
    (B := after4) (S := s3) rfl below4 w3
    (rowsOK_join (rowsOK_join (rowsOK_join (rowsOK_join (rowsOK_join (rowsOK_join r3_0 r3_6) r3_13) r3_22) r3_37) r3_47) r3_72)
#print axioms below3
end Alias29.PairLite.Tape.P1.TrialSeven

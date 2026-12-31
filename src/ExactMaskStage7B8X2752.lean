import ExactMaskStage7B9X2752
namespace Alias29.PairLite.Tape.P1.TrialSeven
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxRecDepth 96000
set_option maxHeartbeats 650000000
set_option exponentiation.threshold 1200000
set_option Elab.async false

def input8 := joinedStep 16 8 7 8 after9
def s8 : Compact.Sheet := (eval% Compact.build 16 8 7 8 after9)
def out8 := Compact.output 8 s8
def after8 := fromSheet 7 8 z8 input8 s8

theorem w8 : wideOK 7 input8 out8 = true := by decide +kernel
#print axioms w8
theorem r8_0 : rowsOK z8 input8 out8 0 6 = true := by decide +kernel
#print axioms r8_0
theorem r8_6 : rowsOK z8 input8 out8 6 13 = true := by decide +kernel
#print axioms r8_6
theorem r8_13 : rowsOK z8 input8 out8 13 28 = true := by decide +kernel
#print axioms r8_13
theorem r8_28 : rowsOK z8 input8 out8 28 46 = true := by decide +kernel
#print axioms r8_28
theorem r8_46 : rowsOK z8 input8 out8 46 81 = true := by decide +kernel
#print axioms r8_46

theorem below8 : Below (play chainPlan 7 8 3) after8 :=
  sheetStep (q := 7) (D := 8) (n := 2) (z := z8) (K := chainPlan)
    (B := after9) (S := s8) rfl below9 w8
    (rowsOK_join (rowsOK_join (rowsOK_join (rowsOK_join r8_0 r8_6) r8_13) r8_28) r8_46)
#print axioms below8
end Alias29.PairLite.Tape.P1.TrialSeven

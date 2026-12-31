import ExactMaskStage7B8X2752
namespace Alias29.PairLite.Tape.P1.TrialSeven
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxRecDepth 96000
set_option maxHeartbeats 650000000
set_option exponentiation.threshold 1200000
set_option Elab.async false

def input7 := joinedStep 16 7 7 8 after8
def s7 : Compact.Sheet := (eval% Compact.build 16 7 7 8 after8)
def out7 := Compact.output 7 s7
def after7 := fromSheet 7 7 z7 input7 s7

theorem w7 : wideOK 7 input7 out7 = true := by decide +kernel
#print axioms w7
theorem r7_0 : rowsOK z7 input7 out7 0 5 = true := by decide +kernel
#print axioms r7_0
theorem r7_5 : rowsOK z7 input7 out7 5 11 = true := by decide +kernel
#print axioms r7_5
theorem r7_11 : rowsOK z7 input7 out7 11 19 = true := by decide +kernel
#print axioms r7_11
theorem r7_19 : rowsOK z7 input7 out7 19 36 = true := by decide +kernel
#print axioms r7_19
theorem r7_36 : rowsOK z7 input7 out7 36 46 = true := by decide +kernel
#print axioms r7_36
theorem r7_46 : rowsOK z7 input7 out7 46 81 = true := by decide +kernel
#print axioms r7_46

theorem below7 : Below (play chainPlan 7 8 4) after7 :=
  sheetStep (q := 7) (D := 8) (n := 3) (z := z7) (K := chainPlan)
    (B := after8) (S := s7) rfl below8 w7
    (rowsOK_join (rowsOK_join (rowsOK_join (rowsOK_join (rowsOK_join r7_0 r7_5) r7_11) r7_19) r7_36) r7_46)
#print axioms below7
end Alias29.PairLite.Tape.P1.TrialSeven

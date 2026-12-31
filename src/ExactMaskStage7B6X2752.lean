import ExactMaskStage7B7X2752
namespace Alias29.PairLite.Tape.P1.TrialSeven
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxRecDepth 96000
set_option maxHeartbeats 650000000
set_option exponentiation.threshold 1200000
set_option Elab.async false

def input6 := joinedStep 16 6 7 8 after7
def s6 : Compact.Sheet := (eval% Compact.build 16 6 7 8 after7)
def out6 := Compact.output 6 s6
def after6 := fromSheet 7 6 z6 input6 s6

theorem w6 : wideOK 7 input6 out6 = true := by decide +kernel
#print axioms w6
theorem r6_0 : rowsOK z6 input6 out6 0 4 = true := by decide +kernel
#print axioms r6_0
theorem r6_4 : rowsOK z6 input6 out6 4 10 = true := by decide +kernel
#print axioms r6_4
theorem r6_10 : rowsOK z6 input6 out6 10 14 = true := by decide +kernel
#print axioms r6_10
theorem r6_14 : rowsOK z6 input6 out6 14 23 = true := by decide +kernel
#print axioms r6_14
theorem r6_23 : rowsOK z6 input6 out6 23 37 = true := by decide +kernel
#print axioms r6_23
theorem r6_37 : rowsOK z6 input6 out6 37 47 = true := by decide +kernel
#print axioms r6_37
theorem r6_47 : rowsOK z6 input6 out6 47 81 = true := by decide +kernel
#print axioms r6_47

theorem below6 : Below (play chainPlan 7 8 5) after6 :=
  sheetStep (q := 7) (D := 8) (n := 4) (z := z6) (K := chainPlan)
    (B := after7) (S := s6) rfl below7 w6
    (rowsOK_join (rowsOK_join (rowsOK_join (rowsOK_join (rowsOK_join (rowsOK_join r6_0 r6_4) r6_10) r6_14) r6_23) r6_37) r6_47)
#print axioms below6
end Alias29.PairLite.Tape.P1.TrialSeven

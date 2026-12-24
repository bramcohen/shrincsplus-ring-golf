import Uniform2754Load23Stage1
import Uniform2754Load23Stage2
import Uniform2754Load23Stage3
import Uniform2754Load23Stage4
import Uniform2754Load23Stage5
import Uniform2754Load23Stage6
import Uniform2754Load23Stage7
import Uniform2754Load23Stage8
import Uniform2754Load23Stage9
import Uniform2754Load23Stage10
noncomputable section
namespace Alias29.Integer.Recover.Load23
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem w1 : Tree.test b1 z1 = true := by decide +kernel
theorem V1 : v1 = uniform 16 23 1 := cached _ _ _ w1 B1
theorem C1 : c1 = phase 16 23 1 := cached _ _ _ q1 A1
theorem A2 : a2 = phase 16 23 2 := phaseNext 16 23 1 _ _ V1 C1
theorem B2 : b2 = uniform 16 23 2 := by unfold b2; rw [V1];rfl
theorem w2 : Tree.test b2 z2 = true := by decide +kernel
theorem V2 : v2 = uniform 16 23 2 := cached _ _ _ w2 B2
theorem C2 : c2 = phase 16 23 2 := cached _ _ _ q2 A2
theorem A3 : a3 = phase 16 23 3 := phaseNext 16 23 2 _ _ V2 C2
theorem B3 : b3 = uniform 16 23 3 := by unfold b3; rw [V2];rfl
theorem w3 : Tree.test b3 z3 = true := by decide +kernel
theorem V3 : v3 = uniform 16 23 3 := cached _ _ _ w3 B3
theorem C3 : c3 = phase 16 23 3 := cached _ _ _ q3 A3
theorem A4 : a4 = phase 16 23 4 := phaseNext 16 23 3 _ _ V3 C3
theorem B4 : b4 = uniform 16 23 4 := by unfold b4; rw [V3];rfl
theorem w4 : Tree.test b4 z4 = true := by decide +kernel
theorem V4 : v4 = uniform 16 23 4 := cached _ _ _ w4 B4
theorem C4 : c4 = phase 16 23 4 := cached _ _ _ q4 A4
theorem A5 : a5 = phase 16 23 5 := phaseNext 16 23 4 _ _ V4 C4
theorem B5 : b5 = uniform 16 23 5 := by unfold b5; rw [V4];rfl
theorem w5 : Tree.test b5 z5 = true := by decide +kernel
theorem V5 : v5 = uniform 16 23 5 := cached _ _ _ w5 B5
theorem C5 : c5 = phase 16 23 5 := cached _ _ _ q5 A5
theorem A6 : a6 = phase 16 23 6 := phaseNext 16 23 5 _ _ V5 C5
theorem B6 : b6 = uniform 16 23 6 := by unfold b6; rw [V5];rfl
theorem w6 : Tree.test b6 z6 = true := by decide +kernel
theorem V6 : v6 = uniform 16 23 6 := cached _ _ _ w6 B6
theorem C6 : c6 = phase 16 23 6 := cached _ _ _ q6 A6
theorem A7 : a7 = phase 16 23 7 := phaseNext 16 23 6 _ _ V6 C6
theorem B7 : b7 = uniform 16 23 7 := by unfold b7; rw [V6];rfl
theorem w7 : Tree.test b7 z7 = true := by decide +kernel
theorem V7 : v7 = uniform 16 23 7 := cached _ _ _ w7 B7
theorem C7 : c7 = phase 16 23 7 := cached _ _ _ q7 A7
theorem A8 : a8 = phase 16 23 8 := phaseNext 16 23 7 _ _ V7 C7
theorem B8 : b8 = uniform 16 23 8 := by unfold b8; rw [V7];rfl
theorem w8 : Tree.test b8 z8 = true := by decide +kernel
theorem V8 : v8 = uniform 16 23 8 := cached _ _ _ w8 B8
theorem C8 : c8 = phase 16 23 8 := cached _ _ _ q8 A8
theorem A9 : a9 = phase 16 23 9 := phaseNext 16 23 8 _ _ V8 C8
theorem B9 : b9 = uniform 16 23 9 := by unfold b9; rw [V8];rfl
theorem w9 : Tree.test b9 z9 = true := by decide +kernel
theorem V9 : v9 = uniform 16 23 9 := cached _ _ _ w9 B9
theorem C9 : c9 = phase 16 23 9 := cached _ _ _ q9 A9
theorem A10 : a10 = phase 16 23 10 := phaseNext 16 23 9 _ _ V9 C9
theorem B10 : b10 = uniform 16 23 10 := by unfold b10; rw [V9];rfl
theorem w10 : Tree.test b10 z10 = true := by decide +kernel
theorem V10 : v10 = uniform 16 23 10 := cached _ _ _ w10 B10
theorem C10 : c10 = phase 16 23 10 := cached _ _ _ q10 A10
theorem A11 : a11 = phase 16 23 11 := phaseNext 16 23 10 _ _ V10 C10
theorem B11 : b11 = uniform 16 23 11 := by unfold b11; rw [V10];rfl
theorem values : runWith 16 23 0 b11 a11 = 74401980960432376724837305105327029217771380072874802 ∧ runWith 16 23 16 b11 a11 = 48073041634905346421418787129447932148481981879515427 := by decide +kernel
theorem result : finishAt 16 23 0 = 74401980960432376724837305105327029217771380072874802 ∧ finishAt 16 23 16 = 48073041634905346421418787129447932148481981879515427 := by
  rw [finishWith _ _ 0 _ _ B11 A11,finishWith _ _ 16 _ _ B11 A11]
  exact values
#print axioms result
namespace W32
theorem VX : v9 = uniform 32 23 9 := V9
theorem CX : c9 = phase 32 23 9 := C9
theorem FH : f10 = phase 32 23 10 := phaseNext 32 23 9 _ _ V9 C9
theorem GH : g10 = uniform 32 23 10 := by unfold g10; rw [VX];rfl
theorem FK : f11 = phase 32 23 11 := phaseNext 32 23 10 _ _ GH FH
theorem GK : g11 = uniform 32 23 11 := by unfold g11; rw [GH];rfl
theorem values : runWith 32 23 0 g11 f11 = 130833305793300559905526281880514035538785244992521164476841 ∧ runWith 32 23 16 g11 f11 = 77506783749040594020119569704330917488687881409995229213008 := by decide +kernel
theorem result : finishAt 32 23 0 = 130833305793300559905526281880514035538785244992521164476841 ∧ finishAt 32 23 16 = 77506783749040594020119569704330917488687881409995229213008 := by
  rw [finishWith _ _ 0 _ _ GK FK,finishWith _ _ 16 _ _ GK FK]
  exact values
#print axioms result
end W32
namespace W64
theorem VX : v9 = uniform 64 23 9 := V9
theorem CX : c9 = phase 64 23 9 := C9
theorem FH : f10 = phase 64 23 10 := phaseNext 64 23 9 _ _ V9 C9
theorem GH : g10 = uniform 64 23 10 := by unfold g10; rw [VX];rfl
theorem FK : f11 = phase 64 23 11 := phaseNext 64 23 10 _ _ GH FH
theorem GK : g11 = uniform 64 23 11 := by unfold g11; rw [GH];rfl
theorem values : runWith 64 23 0 g11 f11 = 279101418353911732489615570152266592290621969483143933420162929192 ∧ runWith 64 23 16 g11 f11 = 158031722652091720851129505507853199055861097409719440938037845450 := by decide +kernel
theorem result : finishAt 64 23 0 = 279101418353911732489615570152266592290621969483143933420162929192 ∧ finishAt 64 23 16 = 158031722652091720851129505507853199055861097409719440938037845450 := by
  rw [finishWith _ _ 0 _ _ GK FK,finishWith _ _ 16 _ _ GK FK]
  exact values
#print axioms result
end W64
end Alias29.Integer.Recover.Load23

import Alias29SizeTest
import Alias29Host
namespace Alias29.Integer.Alias29Check06
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
open scoped Alias29.Integer.Suggest in
def data : List Tree := eval% (Alias29.Integer.Suggest.eval 16 6 true)
def a0 := stopAt 6
theorem A0 : a0 = phase 16 6 0 := rfl
def b0 := fun k => uniform 16 6 0 k
theorem B0 : b0 = uniform 16 6 0 := rfl
def a1 := uncached 16 6 0 b0 a0
theorem A1 : a1 = phase 16 6 1 := phaseNext 16 6 0 _ _ B0 A0
def b1 := fun k => broad 16 6 10 k (memo b0)
theorem B1 : b1 = uniform 16 6 1 := by unfold b1; rw [B0];rfl
def t1 := fetch data 0
theorem q1LLL : Tree.test a1 t1.left.left.left = true := by decide +kernel
theorem q1LLR : Tree.test a1 t1.left.left.right = true := by decide +kernel
theorem q1LL : Tree.test a1 t1.left.left = true := Tree.join _ t1.left.left q1LLL q1LLR
theorem q1LRL : Tree.test a1 t1.left.right.left = true := by decide +kernel
theorem q1LRR : Tree.test a1 t1.left.right.right = true := by decide +kernel
theorem q1LR : Tree.test a1 t1.left.right = true := Tree.join _ t1.left.right q1LRL q1LRR
theorem q1L : Tree.test a1 t1.left = true := Tree.join _ t1.left q1LL q1LR
theorem q1RLL : Tree.test a1 t1.right.left.left = true := by decide +kernel
theorem q1RLR : Tree.test a1 t1.right.left.right = true := by decide +kernel
theorem q1RL : Tree.test a1 t1.right.left = true := Tree.join _ t1.right.left q1RLL q1RLR
theorem q1RRL : Tree.test a1 t1.right.right.left = true := by decide +kernel
theorem q1RRR : Tree.test a1 t1.right.right.right = true := by decide +kernel
theorem q1RR : Tree.test a1 t1.right.right = true := Tree.join _ t1.right.right q1RRL q1RRR
theorem q1R : Tree.test a1 t1.right = true := Tree.join _ t1.right q1RL q1RR
theorem q1 : Tree.test a1 t1 = true := Tree.join _ t1 q1L q1R
def c1 := Tree.read a1 t1
theorem C1 : c1 = phase 16 6 1 := cached _ _ _ q1 A1
def a2 := uncached 16 6 1 b1 c1
theorem A2 : a2 = phase 16 6 2 := phaseNext 16 6 1 _ _ B1 C1
def b2 := fun k => broad 16 6 9 k (memo b1)
theorem B2 : b2 = uniform 16 6 2 := by unfold b2; rw [B1];rfl
def t2 := fetch data 1
theorem q2LL : Tree.test a2 t2.left.left = true := by decide +kernel
theorem q2LR : Tree.test a2 t2.left.right = true := by decide +kernel
theorem q2L : Tree.test a2 t2.left = true := Tree.join _ t2.left q2LL q2LR
theorem q2RL : Tree.test a2 t2.right.left = true := by decide +kernel
theorem q2RR : Tree.test a2 t2.right.right = true := by decide +kernel
theorem q2R : Tree.test a2 t2.right = true := Tree.join _ t2.right q2RL q2RR
theorem q2 : Tree.test a2 t2 = true := Tree.join _ t2 q2L q2R
def c2 := Tree.read a2 t2
theorem C2 : c2 = phase 16 6 2 := cached _ _ _ q2 A2
def a3 := uncached 16 6 2 b2 c2
theorem A3 : a3 = phase 16 6 3 := phaseNext 16 6 2 _ _ B2 C2
def b3 := fun k => broad 16 6 8 k (memo b2)
theorem B3 : b3 = uniform 16 6 3 := by unfold b3; rw [B2];rfl
def t3 := fetch data 2
theorem q3LL : Tree.test a3 t3.left.left = true := by decide +kernel
theorem q3LR : Tree.test a3 t3.left.right = true := by decide +kernel
theorem q3L : Tree.test a3 t3.left = true := Tree.join _ t3.left q3LL q3LR
theorem q3RL : Tree.test a3 t3.right.left = true := by decide +kernel
theorem q3RR : Tree.test a3 t3.right.right = true := by decide +kernel
theorem q3R : Tree.test a3 t3.right = true := Tree.join _ t3.right q3RL q3RR
theorem q3 : Tree.test a3 t3 = true := Tree.join _ t3 q3L q3R
def c3 := Tree.read a3 t3
theorem C3 : c3 = phase 16 6 3 := cached _ _ _ q3 A3
def a4 := uncached 16 6 3 b3 c3
theorem A4 : a4 = phase 16 6 4 := phaseNext 16 6 3 _ _ B3 C3
def b4 := fun k => broad 16 6 7 k (memo b3)
theorem B4 : b4 = uniform 16 6 4 := by unfold b4; rw [B3];rfl
def t4 := fetch data 3
theorem q4LL : Tree.test a4 t4.left.left = true := by decide +kernel
theorem q4LR : Tree.test a4 t4.left.right = true := by decide +kernel
theorem q4L : Tree.test a4 t4.left = true := Tree.join _ t4.left q4LL q4LR
theorem q4RL : Tree.test a4 t4.right.left = true := by decide +kernel
theorem q4RR : Tree.test a4 t4.right.right = true := by decide +kernel
theorem q4R : Tree.test a4 t4.right = true := Tree.join _ t4.right q4RL q4RR
theorem q4 : Tree.test a4 t4 = true := Tree.join _ t4 q4L q4R
def c4 := Tree.read a4 t4
theorem C4 : c4 = phase 16 6 4 := cached _ _ _ q4 A4
def a5 := uncached 16 6 4 b4 c4
theorem A5 : a5 = phase 16 6 5 := phaseNext 16 6 4 _ _ B4 C4
def b5 := fun k => broad 16 6 6 k (memo b4)
theorem B5 : b5 = uniform 16 6 5 := by unfold b5; rw [B4];rfl
def t5 := fetch data 4
theorem q5LL : Tree.test a5 t5.left.left = true := by decide +kernel
theorem q5LR : Tree.test a5 t5.left.right = true := by decide +kernel
theorem q5L : Tree.test a5 t5.left = true := Tree.join _ t5.left q5LL q5LR
theorem q5RL : Tree.test a5 t5.right.left = true := by decide +kernel
theorem q5RR : Tree.test a5 t5.right.right = true := by decide +kernel
theorem q5R : Tree.test a5 t5.right = true := Tree.join _ t5.right q5RL q5RR
theorem q5 : Tree.test a5 t5 = true := Tree.join _ t5 q5L q5R
def c5 := Tree.read a5 t5
theorem C5 : c5 = phase 16 6 5 := cached _ _ _ q5 A5
def a6 := uncached 16 6 5 b5 c5
theorem A6 : a6 = phase 16 6 6 := phaseNext 16 6 5 _ _ B5 C5
def b6 := fun k => broad 16 6 5 k (memo b5)
theorem B6 : b6 = uniform 16 6 6 := by unfold b6; rw [B5];rfl
def t6 := fetch data 5
theorem q6LL : Tree.test a6 t6.left.left = true := by decide +kernel
theorem q6LR : Tree.test a6 t6.left.right = true := by decide +kernel
theorem q6L : Tree.test a6 t6.left = true := Tree.join _ t6.left q6LL q6LR
theorem q6RL : Tree.test a6 t6.right.left = true := by decide +kernel
theorem q6RR : Tree.test a6 t6.right.right = true := by decide +kernel
theorem q6R : Tree.test a6 t6.right = true := Tree.join _ t6.right q6RL q6RR
theorem q6 : Tree.test a6 t6 = true := Tree.join _ t6 q6L q6R
def c6 := Tree.read a6 t6
theorem C6 : c6 = phase 16 6 6 := cached _ _ _ q6 A6
def a7 := uncached 16 6 6 b6 c6
theorem A7 : a7 = phase 16 6 7 := phaseNext 16 6 6 _ _ B6 C6
def b7 := fun k => broad 16 6 4 k (memo b6)
theorem B7 : b7 = uniform 16 6 7 := by unfold b7; rw [B6];rfl
def t7 := fetch data 6
theorem q7LL : Tree.test a7 t7.left.left = true := by decide +kernel
theorem q7LR : Tree.test a7 t7.left.right = true := by decide +kernel
theorem q7L : Tree.test a7 t7.left = true := Tree.join _ t7.left q7LL q7LR
theorem q7RL : Tree.test a7 t7.right.left = true := by decide +kernel
theorem q7RR : Tree.test a7 t7.right.right = true := by decide +kernel
theorem q7R : Tree.test a7 t7.right = true := Tree.join _ t7.right q7RL q7RR
theorem q7 : Tree.test a7 t7 = true := Tree.join _ t7 q7L q7R
def c7 := Tree.read a7 t7
theorem C7 : c7 = phase 16 6 7 := cached _ _ _ q7 A7
def a8 := uncached 16 6 7 b7 c7
theorem A8 : a8 = phase 16 6 8 := phaseNext 16 6 7 _ _ B7 C7
def b8 := fun k => broad 16 6 3 k (memo b7)
theorem B8 : b8 = uniform 16 6 8 := by unfold b8; rw [B7];rfl
def t8 := fetch data 7
theorem q8LL : Tree.test a8 t8.left.left = true := by decide +kernel
theorem q8LR : Tree.test a8 t8.left.right = true := by decide +kernel
theorem q8L : Tree.test a8 t8.left = true := Tree.join _ t8.left q8LL q8LR
theorem q8RL : Tree.test a8 t8.right.left = true := by decide +kernel
theorem q8RR : Tree.test a8 t8.right.right = true := by decide +kernel
theorem q8R : Tree.test a8 t8.right = true := Tree.join _ t8.right q8RL q8RR
theorem q8 : Tree.test a8 t8 = true := Tree.join _ t8 q8L q8R
def c8 := Tree.read a8 t8
theorem C8 : c8 = phase 16 6 8 := cached _ _ _ q8 A8
def a9 := uncached 16 6 8 b8 c8
theorem A9 : a9 = phase 16 6 9 := phaseNext 16 6 8 _ _ B8 C8
def b9 := fun k => broad 16 6 2 k (memo b8)
theorem B9 : b9 = uniform 16 6 9 := by unfold b9; rw [B8];rfl
def t9 := fetch data 8
theorem q9 : Tree.test a9 t9 = true := by decide +kernel
def c9 := Tree.read a9 t9
theorem C9 : c9 = phase 16 6 9 := cached _ _ _ q9 A9
def a10 := uncached 16 6 9 b9 c9
theorem A10 : a10 = phase 16 6 10 := phaseNext 16 6 9 _ _ B9 C9
def b10 := fun k => broad 16 6 1 k (memo b9)
theorem B10 : b10 = uniform 16 6 10 := by unfold b10; rw [B9];rfl
def t10 := fetch data 9
theorem q10 : Tree.test a10 t10 = true := by decide +kernel
def c10 := Tree.read a10 t10
theorem C10 : c10 = phase 16 6 10 := cached _ _ _ q10 A10
def x32 := uncached 32 6 9 b9 c9
theorem X32 : x32 = phase 32 6 10 := phaseNext 32 6 9 _ _ B9 C9
def x64 := uncached 64 6 9 b9 c9
theorem X64 : x64 = phase 64 6 10 := phaseNext 64 6 9 _ _ B9 C9
theorem size1u16 : shapeSafe 6 10 (phase 16 6 1) := by
  rw [←C1]
  decide +kernel
#print axioms size1u16
theorem size2u16 : shapeSafe 6 9 (phase 16 6 2) := by
  rw [←C2]
  decide +kernel
#print axioms size2u16
theorem size3u16 : shapeSafe 6 8 (phase 16 6 3) := by
  rw [←C3]
  decide +kernel
#print axioms size3u16
theorem size4u16 : shapeSafe 6 7 (phase 16 6 4) := by
  rw [←C4]
  decide +kernel
#print axioms size4u16
theorem size5u16 : shapeSafe 6 6 (phase 16 6 5) := by
  rw [←C5]
  decide +kernel
#print axioms size5u16
theorem size6u16 : shapeSafe 6 5 (phase 16 6 6) := by
  rw [←C6]
  decide +kernel
#print axioms size6u16
theorem size7u16 : shapeSafe 6 4 (phase 16 6 7) := by
  rw [←C7]
  decide +kernel
#print axioms size7u16
theorem size8u16 : shapeSafe 6 3 (phase 16 6 8) := by
  rw [←C8]
  decide +kernel
#print axioms size8u16
theorem size9u16 : shapeSafe 6 2 (phase 16 6 9) := by
  rw [←C9]
  decide +kernel
#print axioms size9u16
theorem size10u16 : shapeSafe 6 1 (phase 16 6 10) := by
  rw [←C10]
  decide +kernel
#print axioms size10u16
theorem size10u32 : shapeSafe 6 1 (phase 32 6 10) := by
  rw [←X32]
  decide +kernel
#print axioms size10u32
theorem size10u64 : shapeSafe 6 1 (phase 64 6 10) := by
  rw [←X64]
  decide +kernel
#print axioms size10u64
end Alias29.Integer.Alias29Check06

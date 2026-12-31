import Alias29CheckedStage
import Alias29Check26A
namespace Alias29.Integer.Alias29Check26
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def s0 : CheckedStage 26 0 := ⟨v0,a0,V0,A0⟩
def t1 := fetch data 2
theorem q1L : Tree.test a1 t1.left = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q1L
theorem q1R : Tree.test a1 t1.right = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q1R
theorem q1 : Tree.test a1 t1 = true := Tree.join _ t1 q1L q1R
def s1 := s0.advance data (by decide +kernel) q1
#print axioms s1
end Alias29.Integer.Alias29Check26

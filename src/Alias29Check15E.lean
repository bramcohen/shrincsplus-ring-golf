import Alias29Check15D
namespace Alias29.Integer.Alias29Check15
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def a6 := s5.a
def t6 := fetch data 12
theorem q6 : Tree.test a6 t6 = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q6
def s6 := s5.advance data (by decide +kernel) q6
#print axioms s6
def a7 := s6.a
def t7 := fetch data 14
theorem q7 : Tree.test a7 t7 = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q7
def s7 := s6.advance data (by decide +kernel) q7
#print axioms s7
end Alias29.Integer.Alias29Check15

import Alias29Check19C
namespace Alias29.Integer.Alias29Check19
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def a4 := s3.a
def t4 := fetch data 8
theorem q4 : Tree.test a4 t4 = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q4
def s4 := s3.advance data (by decide +kernel) q4
#print axioms s4
def a5 := s4.a
def t5 := fetch data 10
theorem q5 : Tree.test a5 t5 = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q5
def s5 := s4.advance data (by decide +kernel) q5
#print axioms s5
end Alias29.Integer.Alias29Check19

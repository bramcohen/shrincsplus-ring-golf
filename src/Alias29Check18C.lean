import Alias29Check18B
namespace Alias29.Integer.Alias29Check18
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def a2 := s1.a
def t2 := fetch data 4
theorem q2 : Tree.test a2 t2 = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q2
def s2 := s1.advance data (by decide +kernel) q2
#print axioms s2
def a3 := s2.a
def t3 := fetch data 6
theorem q3 : Tree.test a3 t3 = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q3
def s3 := s2.advance data (by decide +kernel) q3
#print axioms s3
end Alias29.Integer.Alias29Check18

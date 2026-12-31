import Alias29Check17E
namespace Alias29.Integer.Alias29Check17
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def a8 := s7.a
def t8 := fetch data 16
theorem q8 : Tree.test a8 t8 = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q8
def s8 := s7.advance data (by decide +kernel) q8
#print axioms s8
def a9 := s8.a
def t9 := fetch data 18
theorem q9 : Tree.test a9 t9 = true := by
  apply Tree.join <;> apply Tree.join <;> decide +kernel
#print axioms q9
def s9 := s8.advance data (by decide +kernel) q9
#print axioms s9
def v9 := s9.v
def c9 := s9.c
theorem V9 : v9 = uniform 16 17 9 := s9.V
theorem C9 : c9 = phase 16 17 9 := s9.C
#print axioms V9
#print axioms C9
end Alias29.Integer.Alias29Check17

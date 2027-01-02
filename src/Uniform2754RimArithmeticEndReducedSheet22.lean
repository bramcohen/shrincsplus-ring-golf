import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticEndReducedBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce
set_option maxHeartbeats 30000000
set_option maxRecDepth 40000
def data22 : Data := eval% sorted (2,2)
def pages22 : Pages := eval% (List.range 35).map (page data22)
theorem sorted22 : sorted (2,2) = data22 := by decide +kernel
private theorem part22_0 : check data22 pages22 0 7 = true := by decide +kernel
private theorem part22_7 : check data22 pages22 7 7 = true := by decide +kernel
private theorem part22_14 : check data22 pages22 14 7 = true := by decide +kernel
private theorem part22_21 : check data22 pages22 21 7 = true := by decide +kernel
private theorem part22_28 : check data22 pages22 28 7 = true := by decide +kernel

def cert22 : Certified data22 :=
  ⟨pages22,by intro b; cases b <;> decide +kernel,
    (join 0 28 7 (join 0 21 7 (join 0 14 7 (join 0 7 7 (check_ok part22_0) (check_ok part22_7)) (check_ok part22_14)) (check_ok part22_21)) (check_ok part22_28))⟩

#print axioms sorted22
#print axioms part22_0
#print axioms part22_7
#print axioms part22_14
#print axioms part22_21
#print axioms part22_28
#print axioms cert22
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce

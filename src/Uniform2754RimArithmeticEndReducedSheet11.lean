import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticEndReducedBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce
set_option maxHeartbeats 30000000
set_option maxRecDepth 40000
def data11 : Data := eval% sorted (1,1)
def pages11 : Pages := eval% (List.range 35).map (page data11)
theorem sorted11 : sorted (1,1) = data11 := by decide +kernel
private theorem part11_0 : check data11 pages11 0 7 = true := by decide +kernel
private theorem part11_7 : check data11 pages11 7 7 = true := by decide +kernel
private theorem part11_14 : check data11 pages11 14 7 = true := by decide +kernel
private theorem part11_21 : check data11 pages11 21 7 = true := by decide +kernel
private theorem part11_28 : check data11 pages11 28 7 = true := by decide +kernel

def cert11 : Certified data11 :=
  ⟨pages11,by intro b; cases b <;> decide +kernel,
    (join 0 28 7 (join 0 21 7 (join 0 14 7 (join 0 7 7 (check_ok part11_0) (check_ok part11_7)) (check_ok part11_14)) (check_ok part11_21)) (check_ok part11_28))⟩

#print axioms sorted11
#print axioms part11_0
#print axioms part11_7
#print axioms part11_14
#print axioms part11_21
#print axioms part11_28
#print axioms cert11
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce

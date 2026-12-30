import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticEndReducedBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce
set_option maxHeartbeats 30000000
set_option maxRecDepth 40000
def data02 : Data := eval% sorted (0,2)
def pages02 : Pages := eval% (List.range 35).map (page data02)
theorem sorted02 : sorted (0,2) = data02 := by decide +kernel
theorem sorted20 : sorted (2,0) = data02 := by decide +kernel
private theorem part02_0 : check data02 pages02 0 7 = true := by decide +kernel
private theorem part02_7 : check data02 pages02 7 7 = true := by decide +kernel
private theorem part02_14 : check data02 pages02 14 7 = true := by decide +kernel
private theorem part02_21 : check data02 pages02 21 7 = true := by decide +kernel
private theorem part02_28 : check data02 pages02 28 7 = true := by decide +kernel

def cert02 : Certified data02 :=
  ⟨pages02,by intro b; cases b <;> decide +kernel,
    (join 0 28 7 (join 0 21 7 (join 0 14 7 (join 0 7 7 (check_ok part02_0) (check_ok part02_7)) (check_ok part02_14)) (check_ok part02_21)) (check_ok part02_28))⟩

#print axioms sorted02
#print axioms sorted20
#print axioms part02_0
#print axioms part02_7
#print axioms part02_14
#print axioms part02_21
#print axioms part02_28
#print axioms cert02
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce

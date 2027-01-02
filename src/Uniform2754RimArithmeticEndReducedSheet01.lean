import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticEndReducedBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce
set_option maxHeartbeats 30000000
set_option maxRecDepth 40000
def data01 : Data := eval% sorted (0,1)
def pages01 : Pages := eval% (List.range 35).map (page data01)
theorem sorted01 : sorted (0,1) = data01 := by decide +kernel
theorem sorted10 : sorted (1,0) = data01 := by decide +kernel
private theorem part01_0 : check data01 pages01 0 7 = true := by decide +kernel
private theorem part01_7 : check data01 pages01 7 7 = true := by decide +kernel
private theorem part01_14 : check data01 pages01 14 7 = true := by decide +kernel
private theorem part01_21 : check data01 pages01 21 7 = true := by decide +kernel
private theorem part01_28 : check data01 pages01 28 7 = true := by decide +kernel

def cert01 : Certified data01 :=
  ⟨pages01,by intro b; cases b <;> decide +kernel,
    (join 0 28 7 (join 0 21 7 (join 0 14 7 (join 0 7 7 (check_ok part01_0) (check_ok part01_7)) (check_ok part01_14)) (check_ok part01_21)) (check_ok part01_28))⟩

#print axioms sorted01
#print axioms sorted10
#print axioms part01_0
#print axioms part01_7
#print axioms part01_14
#print axioms part01_21
#print axioms part01_28
#print axioms cert01
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce

import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticEndReducedBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce
set_option maxHeartbeats 30000000
set_option maxRecDepth 40000
def data12 : Data := eval% sorted (1,2)
def pages12 : Pages := eval% (List.range 35).map (page data12)
theorem sorted12 : sorted (1,2) = data12 := by decide +kernel
theorem sorted21 : sorted (2,1) = data12 := by decide +kernel
private theorem part12_0 : check data12 pages12 0 7 = true := by decide +kernel
private theorem part12_7 : check data12 pages12 7 7 = true := by decide +kernel
private theorem part12_14 : check data12 pages12 14 7 = true := by decide +kernel
private theorem part12_21 : check data12 pages12 21 7 = true := by decide +kernel
private theorem part12_28 : check data12 pages12 28 7 = true := by decide +kernel

def cert12 : Certified data12 :=
  ⟨pages12,by intro b; cases b <;> decide +kernel,
    (join 0 28 7 (join 0 21 7 (join 0 14 7 (join 0 7 7 (check_ok part12_0) (check_ok part12_7)) (check_ok part12_14)) (check_ok part12_21)) (check_ok part12_28))⟩

#print axioms sorted12
#print axioms sorted21
#print axioms part12_0
#print axioms part12_7
#print axioms part12_14
#print axioms part12_21
#print axioms part12_28
#print axioms cert12
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce

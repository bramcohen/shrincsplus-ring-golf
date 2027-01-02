import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticEndReducedBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce
set_option maxHeartbeats 30000000
set_option maxRecDepth 40000
def data00 : Data := eval% sorted (0,0)
def pages00 : Pages := eval% (List.range 35).map (page data00)
theorem sorted00 : sorted (0,0) = data00 := by decide +kernel
private theorem part00_0 : check data00 pages00 0 7 = true := by decide +kernel
private theorem part00_7 : check data00 pages00 7 7 = true := by decide +kernel
private theorem part00_14 : check data00 pages00 14 7 = true := by decide +kernel
private theorem part00_21 : check data00 pages00 21 7 = true := by decide +kernel
private theorem part00_28 : check data00 pages00 28 7 = true := by decide +kernel

def cert00 : Certified data00 :=
  ⟨pages00,by intro b; cases b <;> decide +kernel,
    (join 0 28 7 (join 0 21 7 (join 0 14 7 (join 0 7 7 (check_ok part00_0) (check_ok part00_7)) (check_ok part00_14)) (check_ok part00_21)) (check_ok part00_28))⟩

#print axioms sorted00
#print axioms part00_0
#print axioms part00_7
#print axioms part00_14
#print axioms part00_21
#print axioms part00_28
#print axioms cert00
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce

import Uniform2754RimArithmeticEndReducedPages00
import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticEndReducedBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce
set_option maxHeartbeats 30000000
set_option maxRecDepth 40000
namespace Trial00
def data00 : Data := eval% sorted (0,0)
def pages00 : Pages := eval% (List.range 35).map (page data00)
theorem sorted00 : sorted (0,0) = data00 := by decide +kernel
theorem sameData : data00 = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce.data00 :=
  sorted00.symm.trans _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce.sorted00
theorem samePages : pages00 = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce.pages00 := rfl
#print axioms sorted00
#print axioms sameData
#print axioms samePages
end Trial00
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce

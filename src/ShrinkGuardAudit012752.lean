import Uniform2754RimArithmeticEndReducedPages01
import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticEndReducedBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce
set_option maxHeartbeats 30000000
set_option maxRecDepth 40000
namespace Trial01
def data01 : Data := eval% sorted (0,1)
def pages01 : Pages := eval% (List.range 35).map (page data01)
theorem sorted01 : sorted (0,1) = data01 := by decide +kernel
theorem sameData : data01 = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce.data01 :=
  sorted01.symm.trans _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce.sorted01
theorem samePages : pages01 = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce.pages01 := rfl
#print axioms sorted01
#print axioms sameData
#print axioms samePages
end Trial01
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce

import Uniform2754LoadPrefix
import Alias29Check21B
import Uniform2754Load21Defs
noncomputable section
namespace Alias29.Integer.Recover.Load21
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q1LR : Tree.test a1 t1.left.right = true :=
  prefixTest (q := 21) (d := 1) (by decide) a1 A1 Alias29.Integer.Alias29Check21.s1 t1.left.right (by decide +kernel)

#print axioms q1LR

end Alias29.Integer.Recover.Load21

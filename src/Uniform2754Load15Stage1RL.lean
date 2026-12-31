import Uniform2754LoadPrefix
import Alias29Check15B
import Uniform2754Load15Defs
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q1RL : Tree.test a1 t1.right.left = true :=
  Tree.join _ t1.right.left
    (Tree.join _ t1.right.left.left
      (prefixTest (q := 15) (d := 1) (by decide) a1 A1 Alias29.Integer.Alias29Check15.s1 t1.right.left.left.left (by decide +kernel))
      (Tree.join _ t1.right.left.left.right
        (Tree.join _ t1.right.left.left.right.left
          (prefixTest (q := 15) (d := 1) (by decide) a1 A1 Alias29.Integer.Alias29Check15.s1 t1.right.left.left.right.left.left (by decide +kernel))
          (by decide +kernel))
        (by apply Tree.join <;> decide +kernel)))
    (by apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel)

#print axioms q1RL

end Alias29.Integer.Recover.Load15

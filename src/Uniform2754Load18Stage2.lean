import Uniform2754LoadPrefix
import Alias29Check18C
import Uniform2754Load18Stage1
import Uniform2754Load18Defs
noncomputable section
namespace Alias29.Integer.Recover.Load18
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem w1 : Tree.test b1 z1 = true := by decide +kernel
theorem V1 : v1 = uniform 16 18 1 := cached _ _ _ w1 B1
theorem C1 : c1 = phase 16 18 1 := cached _ _ _ q1 A1
theorem A2 : a2 = phase 16 18 2 := phaseNext 16 18 1 _ _ V1 C1
#print axioms w1
#print axioms V1
#print axioms C1
#print axioms A2

theorem q2LL : Tree.test a2 t2.left.left = true :=
  prefixTest (q := 18) (d := 2) (by decide) a2 A2 Alias29.Integer.Alias29Check18.s2 t2.left.left (by decide +kernel)

#print axioms q2LL

theorem q2LR : Tree.test a2 t2.left.right = true :=
  Tree.join _ t2.left.right
    (Tree.join _ t2.left.right.left
      (prefixTest (q := 18) (d := 2) (by decide) a2 A2 Alias29.Integer.Alias29Check18.s2 t2.left.right.left.left (by decide +kernel))
      (Tree.join _ t2.left.right.left.right
        (prefixTest (q := 18) (d := 2) (by decide) a2 A2 Alias29.Integer.Alias29Check18.s2 t2.left.right.left.right.left (by decide +kernel))
        (by apply Tree.join <;> decide +kernel)))
    (by apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel)

#print axioms q2LR

theorem q2RL : Tree.test a2 t2.right.left = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q2RL

theorem q2RR : Tree.test a2 t2.right.right = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q2RR

theorem q2 : Tree.test a2 t2 = true :=
  Tree.join _ t2 (Tree.join _ t2.left q2LL q2LR) (Tree.join _ t2.right q2RL q2RR)

#print axioms q2

end Alias29.Integer.Recover.Load18

import Uniform2754LoadPrefix
import Alias29Check17C
import Uniform2754Load17Stage2
import Uniform2754Load17Defs
noncomputable section
namespace Alias29.Integer.Recover.Load17
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem B2 : b2 = uniform 16 17 2 := by unfold b2; rw [V1];rfl
theorem w2 : Tree.test b2 z2 = true := by decide +kernel
theorem V2 : v2 = uniform 16 17 2 := cached _ _ _ w2 B2
theorem C2 : c2 = phase 16 17 2 := cached _ _ _ q2 A2
theorem A3 : a3 = phase 16 17 3 := phaseNext 16 17 2 _ _ V2 C2
#print axioms B2
#print axioms w2
#print axioms V2
#print axioms C2
#print axioms A3

theorem q3LL : Tree.test a3 t3.left.left = true :=
  Tree.join _ t3.left.left
    (prefixTest (q := 17) (d := 3) (by decide) a3 A3 Alias29.Integer.Alias29Check17.s3 t3.left.left.left (by decide +kernel))
    (Tree.join _ t3.left.left.right
      (prefixTest (q := 17) (d := 3) (by decide) a3 A3 Alias29.Integer.Alias29Check17.s3 t3.left.left.right.left (by decide +kernel))
      (by apply Tree.join <;> apply Tree.join <;> decide +kernel))

#print axioms q3LL

theorem q3LR : Tree.test a3 t3.left.right = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q3LR

theorem q3RL : Tree.test a3 t3.right.left = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q3RL

theorem q3RR : Tree.test a3 t3.right.right = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q3RR

theorem q3 : Tree.test a3 t3 = true :=
  Tree.join _ t3 (Tree.join _ t3.left q3LL q3LR) (Tree.join _ t3.right q3RL q3RR)

#print axioms q3

end Alias29.Integer.Recover.Load17

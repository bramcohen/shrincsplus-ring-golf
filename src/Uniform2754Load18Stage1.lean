import Uniform2754LoadPrefix
import Alias29Check18B
import Uniform2754Load18Defs
noncomputable section
namespace Alias29.Integer.Recover.Load18
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem firstHalf : Tree.test a1 t1.left = true :=
  prefixTest (q := 18) (d := 1) (by decide) a1 A1 Alias29.Integer.Alias29Check18.s1 t1.left (by decide +kernel)
#print axioms firstHalf

theorem q1LL : Tree.test a1 t1.left.left = true :=
  (children a1 t1.left firstHalf).1

#print axioms q1LL

theorem q1LR : Tree.test a1 t1.left.right = true :=
  (children a1 t1.left firstHalf).2

#print axioms q1LR

theorem q1RL : Tree.test a1 t1.right.left = true :=
  Tree.join _ t1.right.left
    (Tree.join _ t1.right.left.left
      (prefixTest (q := 18) (d := 1) (by decide) a1 A1 Alias29.Integer.Alias29Check18.s1 t1.right.left.left.left (by decide +kernel))
      (Tree.join _ t1.right.left.left.right
        (Tree.join _ t1.right.left.left.right.left
          (prefixTest (q := 18) (d := 1) (by decide) a1 A1 Alias29.Integer.Alias29Check18.s1 t1.right.left.left.right.left.left (by decide +kernel))
          (by decide +kernel))
        (by apply Tree.join <;> decide +kernel)))
    (by apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel)

#print axioms q1RL

theorem q1RR : Tree.test a1 t1.right.right = true := by
  apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> apply Tree.join <;> decide +kernel

#print axioms q1RR

theorem q1 : Tree.test a1 t1 = true :=
  Tree.join _ t1 (Tree.join _ t1.left q1LL q1LR) (Tree.join _ t1.right q1RL q1RR)

#print axioms q1

end Alias29.Integer.Recover.Load18

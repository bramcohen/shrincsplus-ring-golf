import Uniform2754LoadPrefix
import Alias29Check16B
import Uniform2754Load16Defs
namespace Alias29.Integer.Recover.Load16
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem q1LL : Tree.test a1 t1.left.left = true :=
  prefixTest A1 Alias29Check16.s1 (by decide) (by decide +kernel)
#print axioms q1LL

theorem q1LR : Tree.test a1 t1.left.right = true :=
  prefixTest A1 Alias29Check16.s1 (by decide) (by decide +kernel)
#print axioms q1LR

theorem q1RL : Tree.test a1 t1.right.left = true :=
  Tree.join _ t1.right.left
    (Tree.join _ t1.right.left.left
      (prefixTest A1 Alias29Check16.s1 (by decide) (by decide +kernel))
      (Tree.join _ t1.right.left.left.right
        (Tree.join _ t1.right.left.left.right.left
          (prefixTest A1 Alias29Check16.s1 (by decide) (by decide +kernel))
          (by decide +kernel))
        (by apply Tree.join <;> decide +kernel)))
    (by apply four <;> apply Tree.join <;> decide +kernel)
#print axioms q1RL

theorem q1RR : Tree.test a1 t1.right.right = true := by
  apply four <;> apply four <;> decide +kernel
#print axioms q1RR

theorem q1 : Tree.test a1 t1 = true :=
  four _ _ q1LL q1LR q1RL q1RR
#print axioms q1

end Alias29.Integer.Recover.Load16

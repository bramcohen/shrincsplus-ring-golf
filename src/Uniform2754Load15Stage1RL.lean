import Uniform2754LoadPrefix
import Alias29Check15B
import Uniform2754Load15Defs
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem q1RL : Tree.test a1 t1.right.left = true :=
  Tree.join _ t1.right.left
    (Tree.join _ t1.right.left.left
      (prefixTest A1 Alias29Check15.s1 (by decide) (by decide +kernel))
      (Tree.join _ t1.right.left.left.right
        (Tree.join _ t1.right.left.left.right.left
          (prefixTest A1 Alias29Check15.s1 (by decide) (by decide +kernel))
          (by decide +kernel))
        (by apply Tree.join <;> decide +kernel)))
    (by apply four <;> apply Tree.join <;> decide +kernel)
#print axioms q1RL

end Alias29.Integer.Recover.Load15

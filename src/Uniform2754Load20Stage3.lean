import Alias29Check20C
import Uniform2754Load20Stage2
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem B2 : b2 = uniform 16 20 2 := by unfold b2; rw [V1];rfl
theorem w2 : Tree.test b2 z2 = true := by decide +kernel
theorem V2 : v2 = uniform 16 20 2 := cached _ _ _ w2 B2
theorem C2 : c2 = phase 16 20 2 := cached _ _ _ q2 A2
theorem A3 : a3 = phase 16 20 3 := phaseNext 16 20 2 _ _ V2 C2
#print axioms B2
#print axioms w2
#print axioms V2
#print axioms C2
#print axioms A3

theorem q3LL : Tree.test a3 t3.left.left = true :=
  Tree.join _ t3.left.left
    (prefixTest A3 Alias29Check20.s3 (by decide) (by decide +kernel))
    (Tree.join _ t3.left.left.right
      (prefixTest A3 Alias29Check20.s3 (by decide) (by decide +kernel))
      (by apply four <;> decide +kernel))
#print axioms q3LL

theorem q3LR : Tree.test a3 t3.left.right = true := by
  apply four <;> apply four <;> decide +kernel
#print axioms q3LR

theorem q3RL : Tree.test a3 t3.right.left = true := by
  apply four <;> apply four <;> decide +kernel
#print axioms q3RL

theorem q3RR : Tree.test a3 t3.right.right = true := by
  apply four <;> apply four <;> decide +kernel
#print axioms q3RR

theorem q3 : Tree.test a3 t3 = true :=
  four _ _ q3LL q3LR q3RL q3RR
#print axioms q3

end Alias29.Integer.Recover.Load20

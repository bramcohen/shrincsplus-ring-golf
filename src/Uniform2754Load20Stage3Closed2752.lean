import Uniform2754Load20Stage2Closed2752
import Alias29Check20C

/-! Shrink2752.md, S with no added traversal certificate. -/
noncomputable section
namespace Alias29.Integer.Recover.Load20.Closed
set_option autoImplicit false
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

def via3 := EarlyReuse.filtered (2^20) Alias29Check20.t3 a3

theorem via3_eq : via3 = a3 :=
  EarlyReuse.transport (u := 16) (q := 20) (d := 3) (by decide) A3 Alias29Check20.A3 Alias29Check20.q3

private theorem q3LLLLLL : Tree.test via3 t3.left.left.left.left.left.left = true := by decide +kernel
private theorem q3LLLLLR : Tree.test via3 t3.left.left.left.left.left.right = true := by decide +kernel
private theorem q3LLLLL : Tree.test via3 t3.left.left.left.left.left = true := Tree.join _ t3.left.left.left.left.left q3LLLLLL q3LLLLLR
private theorem q3LLLLRL : Tree.test via3 t3.left.left.left.left.right.left = true := by decide +kernel
private theorem q3LLLLRR : Tree.test via3 t3.left.left.left.left.right.right = true := by decide +kernel
private theorem q3LLLLR : Tree.test via3 t3.left.left.left.left.right = true := Tree.join _ t3.left.left.left.left.right q3LLLLRL q3LLLLRR
private theorem q3LLLL : Tree.test via3 t3.left.left.left.left = true := Tree.join _ t3.left.left.left.left q3LLLLL q3LLLLR
private theorem q3LLLRLL : Tree.test via3 t3.left.left.left.right.left.left = true := by decide +kernel
private theorem q3LLLRLR : Tree.test via3 t3.left.left.left.right.left.right = true := by decide +kernel
private theorem q3LLLRL : Tree.test via3 t3.left.left.left.right.left = true := Tree.join _ t3.left.left.left.right.left q3LLLRLL q3LLLRLR
private theorem q3LLLRRL : Tree.test via3 t3.left.left.left.right.right.left = true := by decide +kernel
private theorem q3LLLRRR : Tree.test via3 t3.left.left.left.right.right.right = true := by decide +kernel
private theorem q3LLLRR : Tree.test via3 t3.left.left.left.right.right = true := Tree.join _ t3.left.left.left.right.right q3LLLRRL q3LLLRRR
private theorem q3LLLR : Tree.test via3 t3.left.left.left.right = true := Tree.join _ t3.left.left.left.right q3LLLRL q3LLLRR
private theorem q3LLL : Tree.test via3 t3.left.left.left = true := Tree.join _ t3.left.left.left q3LLLL q3LLLR
private theorem q3LLRLLL : Tree.test via3 t3.left.left.right.left.left.left = true := by decide +kernel
private theorem q3LLRLLR : Tree.test via3 t3.left.left.right.left.left.right = true := by decide +kernel
private theorem q3LLRLL : Tree.test via3 t3.left.left.right.left.left = true := Tree.join _ t3.left.left.right.left.left q3LLRLLL q3LLRLLR
private theorem q3LLRLRL : Tree.test via3 t3.left.left.right.left.right.left = true := by decide +kernel
private theorem q3LLRLRR : Tree.test via3 t3.left.left.right.left.right.right = true := by decide +kernel
private theorem q3LLRLR : Tree.test via3 t3.left.left.right.left.right = true := Tree.join _ t3.left.left.right.left.right q3LLRLRL q3LLRLRR
private theorem q3LLRL : Tree.test via3 t3.left.left.right.left = true := Tree.join _ t3.left.left.right.left q3LLRLL q3LLRLR
private theorem q3LLRRLL : Tree.test via3 t3.left.left.right.right.left.left = true := by decide +kernel
private theorem q3LLRRLR : Tree.test via3 t3.left.left.right.right.left.right = true := by decide +kernel
private theorem q3LLRRL : Tree.test via3 t3.left.left.right.right.left = true := Tree.join _ t3.left.left.right.right.left q3LLRRLL q3LLRRLR
private theorem q3LLRRRL : Tree.test via3 t3.left.left.right.right.right.left = true := by decide +kernel
private theorem q3LLRRRR : Tree.test via3 t3.left.left.right.right.right.right = true := by decide +kernel
private theorem q3LLRRR : Tree.test via3 t3.left.left.right.right.right = true := Tree.join _ t3.left.left.right.right.right q3LLRRRL q3LLRRRR
private theorem q3LLRR : Tree.test via3 t3.left.left.right.right = true := Tree.join _ t3.left.left.right.right q3LLRRL q3LLRRR
private theorem q3LLR : Tree.test via3 t3.left.left.right = true := Tree.join _ t3.left.left.right q3LLRL q3LLRR
private theorem q3LL : Tree.test via3 t3.left.left = true := Tree.join _ t3.left.left q3LLL q3LLR
private theorem q3LRLLLL : Tree.test via3 t3.left.right.left.left.left.left = true := by decide +kernel
private theorem q3LRLLLR : Tree.test via3 t3.left.right.left.left.left.right = true := by decide +kernel
private theorem q3LRLLL : Tree.test via3 t3.left.right.left.left.left = true := Tree.join _ t3.left.right.left.left.left q3LRLLLL q3LRLLLR
private theorem q3LRLLRL : Tree.test via3 t3.left.right.left.left.right.left = true := by decide +kernel
private theorem q3LRLLRR : Tree.test via3 t3.left.right.left.left.right.right = true := by decide +kernel
private theorem q3LRLLR : Tree.test via3 t3.left.right.left.left.right = true := Tree.join _ t3.left.right.left.left.right q3LRLLRL q3LRLLRR
private theorem q3LRLL : Tree.test via3 t3.left.right.left.left = true := Tree.join _ t3.left.right.left.left q3LRLLL q3LRLLR
private theorem q3LRLRLL : Tree.test via3 t3.left.right.left.right.left.left = true := by decide +kernel
private theorem q3LRLRLR : Tree.test via3 t3.left.right.left.right.left.right = true := by decide +kernel
private theorem q3LRLRL : Tree.test via3 t3.left.right.left.right.left = true := Tree.join _ t3.left.right.left.right.left q3LRLRLL q3LRLRLR
private theorem q3LRLRRL : Tree.test via3 t3.left.right.left.right.right.left = true := by decide +kernel
private theorem q3LRLRRR : Tree.test via3 t3.left.right.left.right.right.right = true := by decide +kernel
private theorem q3LRLRR : Tree.test via3 t3.left.right.left.right.right = true := Tree.join _ t3.left.right.left.right.right q3LRLRRL q3LRLRRR
private theorem q3LRLR : Tree.test via3 t3.left.right.left.right = true := Tree.join _ t3.left.right.left.right q3LRLRL q3LRLRR
private theorem q3LRL : Tree.test via3 t3.left.right.left = true := Tree.join _ t3.left.right.left q3LRLL q3LRLR
private theorem q3LRRLLL : Tree.test via3 t3.left.right.right.left.left.left = true := by decide +kernel
private theorem q3LRRLLR : Tree.test via3 t3.left.right.right.left.left.right = true := by decide +kernel
private theorem q3LRRLL : Tree.test via3 t3.left.right.right.left.left = true := Tree.join _ t3.left.right.right.left.left q3LRRLLL q3LRRLLR
private theorem q3LRRLRL : Tree.test via3 t3.left.right.right.left.right.left = true := by decide +kernel
private theorem q3LRRLRR : Tree.test via3 t3.left.right.right.left.right.right = true := by decide +kernel
private theorem q3LRRLR : Tree.test via3 t3.left.right.right.left.right = true := Tree.join _ t3.left.right.right.left.right q3LRRLRL q3LRRLRR
private theorem q3LRRL : Tree.test via3 t3.left.right.right.left = true := Tree.join _ t3.left.right.right.left q3LRRLL q3LRRLR
private theorem q3LRRRLL : Tree.test via3 t3.left.right.right.right.left.left = true := by decide +kernel
private theorem q3LRRRLR : Tree.test via3 t3.left.right.right.right.left.right = true := by decide +kernel
private theorem q3LRRRL : Tree.test via3 t3.left.right.right.right.left = true := Tree.join _ t3.left.right.right.right.left q3LRRRLL q3LRRRLR
private theorem q3LRRRRL : Tree.test via3 t3.left.right.right.right.right.left = true := by decide +kernel
private theorem q3LRRRRR : Tree.test via3 t3.left.right.right.right.right.right = true := by decide +kernel
private theorem q3LRRRR : Tree.test via3 t3.left.right.right.right.right = true := Tree.join _ t3.left.right.right.right.right q3LRRRRL q3LRRRRR
private theorem q3LRRR : Tree.test via3 t3.left.right.right.right = true := Tree.join _ t3.left.right.right.right q3LRRRL q3LRRRR
private theorem q3LRR : Tree.test via3 t3.left.right.right = true := Tree.join _ t3.left.right.right q3LRRL q3LRRR
private theorem q3LR : Tree.test via3 t3.left.right = true := Tree.join _ t3.left.right q3LRL q3LRR
private theorem q3L : Tree.test via3 t3.left = true := Tree.join _ t3.left q3LL q3LR
private theorem q3RLLLLL : Tree.test via3 t3.right.left.left.left.left.left = true := by decide +kernel
private theorem q3RLLLLR : Tree.test via3 t3.right.left.left.left.left.right = true := by decide +kernel
private theorem q3RLLLL : Tree.test via3 t3.right.left.left.left.left = true := Tree.join _ t3.right.left.left.left.left q3RLLLLL q3RLLLLR
private theorem q3RLLLRL : Tree.test via3 t3.right.left.left.left.right.left = true := by decide +kernel
private theorem q3RLLLRR : Tree.test via3 t3.right.left.left.left.right.right = true := by decide +kernel
private theorem q3RLLLR : Tree.test via3 t3.right.left.left.left.right = true := Tree.join _ t3.right.left.left.left.right q3RLLLRL q3RLLLRR
private theorem q3RLLL : Tree.test via3 t3.right.left.left.left = true := Tree.join _ t3.right.left.left.left q3RLLLL q3RLLLR
private theorem q3RLLRLL : Tree.test via3 t3.right.left.left.right.left.left = true := by decide +kernel
private theorem q3RLLRLR : Tree.test via3 t3.right.left.left.right.left.right = true := by decide +kernel
private theorem q3RLLRL : Tree.test via3 t3.right.left.left.right.left = true := Tree.join _ t3.right.left.left.right.left q3RLLRLL q3RLLRLR
private theorem q3RLLRRL : Tree.test via3 t3.right.left.left.right.right.left = true := by decide +kernel
private theorem q3RLLRRR : Tree.test via3 t3.right.left.left.right.right.right = true := by decide +kernel
private theorem q3RLLRR : Tree.test via3 t3.right.left.left.right.right = true := Tree.join _ t3.right.left.left.right.right q3RLLRRL q3RLLRRR
private theorem q3RLLR : Tree.test via3 t3.right.left.left.right = true := Tree.join _ t3.right.left.left.right q3RLLRL q3RLLRR
private theorem q3RLL : Tree.test via3 t3.right.left.left = true := Tree.join _ t3.right.left.left q3RLLL q3RLLR
private theorem q3RLRLLL : Tree.test via3 t3.right.left.right.left.left.left = true := by decide +kernel
private theorem q3RLRLLR : Tree.test via3 t3.right.left.right.left.left.right = true := by decide +kernel
private theorem q3RLRLL : Tree.test via3 t3.right.left.right.left.left = true := Tree.join _ t3.right.left.right.left.left q3RLRLLL q3RLRLLR
private theorem q3RLRLRL : Tree.test via3 t3.right.left.right.left.right.left = true := by decide +kernel
private theorem q3RLRLRR : Tree.test via3 t3.right.left.right.left.right.right = true := by decide +kernel
private theorem q3RLRLR : Tree.test via3 t3.right.left.right.left.right = true := Tree.join _ t3.right.left.right.left.right q3RLRLRL q3RLRLRR
private theorem q3RLRL : Tree.test via3 t3.right.left.right.left = true := Tree.join _ t3.right.left.right.left q3RLRLL q3RLRLR
private theorem q3RLRRLL : Tree.test via3 t3.right.left.right.right.left.left = true := by decide +kernel
private theorem q3RLRRLR : Tree.test via3 t3.right.left.right.right.left.right = true := by decide +kernel
private theorem q3RLRRL : Tree.test via3 t3.right.left.right.right.left = true := Tree.join _ t3.right.left.right.right.left q3RLRRLL q3RLRRLR
private theorem q3RLRRRL : Tree.test via3 t3.right.left.right.right.right.left = true := by decide +kernel
private theorem q3RLRRRR : Tree.test via3 t3.right.left.right.right.right.right = true := by decide +kernel
private theorem q3RLRRR : Tree.test via3 t3.right.left.right.right.right = true := Tree.join _ t3.right.left.right.right.right q3RLRRRL q3RLRRRR
private theorem q3RLRR : Tree.test via3 t3.right.left.right.right = true := Tree.join _ t3.right.left.right.right q3RLRRL q3RLRRR
private theorem q3RLR : Tree.test via3 t3.right.left.right = true := Tree.join _ t3.right.left.right q3RLRL q3RLRR
private theorem q3RL : Tree.test via3 t3.right.left = true := Tree.join _ t3.right.left q3RLL q3RLR
private theorem q3RRLLLL : Tree.test via3 t3.right.right.left.left.left.left = true := by decide +kernel
private theorem q3RRLLLR : Tree.test via3 t3.right.right.left.left.left.right = true := by decide +kernel
private theorem q3RRLLL : Tree.test via3 t3.right.right.left.left.left = true := Tree.join _ t3.right.right.left.left.left q3RRLLLL q3RRLLLR
private theorem q3RRLLRL : Tree.test via3 t3.right.right.left.left.right.left = true := by decide +kernel
private theorem q3RRLLRR : Tree.test via3 t3.right.right.left.left.right.right = true := by decide +kernel
private theorem q3RRLLR : Tree.test via3 t3.right.right.left.left.right = true := Tree.join _ t3.right.right.left.left.right q3RRLLRL q3RRLLRR
private theorem q3RRLL : Tree.test via3 t3.right.right.left.left = true := Tree.join _ t3.right.right.left.left q3RRLLL q3RRLLR
private theorem q3RRLRLL : Tree.test via3 t3.right.right.left.right.left.left = true := by decide +kernel
private theorem q3RRLRLR : Tree.test via3 t3.right.right.left.right.left.right = true := by decide +kernel
private theorem q3RRLRL : Tree.test via3 t3.right.right.left.right.left = true := Tree.join _ t3.right.right.left.right.left q3RRLRLL q3RRLRLR
private theorem q3RRLRRL : Tree.test via3 t3.right.right.left.right.right.left = true := by decide +kernel
private theorem q3RRLRRR : Tree.test via3 t3.right.right.left.right.right.right = true := by decide +kernel
private theorem q3RRLRR : Tree.test via3 t3.right.right.left.right.right = true := Tree.join _ t3.right.right.left.right.right q3RRLRRL q3RRLRRR
private theorem q3RRLR : Tree.test via3 t3.right.right.left.right = true := Tree.join _ t3.right.right.left.right q3RRLRL q3RRLRR
private theorem q3RRL : Tree.test via3 t3.right.right.left = true := Tree.join _ t3.right.right.left q3RRLL q3RRLR
private theorem q3RRRLLL : Tree.test via3 t3.right.right.right.left.left.left = true := by decide +kernel
private theorem q3RRRLLR : Tree.test via3 t3.right.right.right.left.left.right = true := by decide +kernel
private theorem q3RRRLL : Tree.test via3 t3.right.right.right.left.left = true := Tree.join _ t3.right.right.right.left.left q3RRRLLL q3RRRLLR
private theorem q3RRRLRL : Tree.test via3 t3.right.right.right.left.right.left = true := by decide +kernel
private theorem q3RRRLRR : Tree.test via3 t3.right.right.right.left.right.right = true := by decide +kernel
private theorem q3RRRLR : Tree.test via3 t3.right.right.right.left.right = true := Tree.join _ t3.right.right.right.left.right q3RRRLRL q3RRRLRR
private theorem q3RRRL : Tree.test via3 t3.right.right.right.left = true := Tree.join _ t3.right.right.right.left q3RRRLL q3RRRLR
private theorem q3RRRRLL : Tree.test via3 t3.right.right.right.right.left.left = true := by decide +kernel
private theorem q3RRRRLR : Tree.test via3 t3.right.right.right.right.left.right = true := by decide +kernel
private theorem q3RRRRL : Tree.test via3 t3.right.right.right.right.left = true := Tree.join _ t3.right.right.right.right.left q3RRRRLL q3RRRRLR
private theorem q3RRRRRL : Tree.test via3 t3.right.right.right.right.right.left = true := by decide +kernel
private theorem q3RRRRRR : Tree.test via3 t3.right.right.right.right.right.right = true := by decide +kernel
private theorem q3RRRRR : Tree.test via3 t3.right.right.right.right.right = true := Tree.join _ t3.right.right.right.right.right q3RRRRRL q3RRRRRR
private theorem q3RRRR : Tree.test via3 t3.right.right.right.right = true := Tree.join _ t3.right.right.right.right q3RRRRL q3RRRRR
private theorem q3RRR : Tree.test via3 t3.right.right.right = true := Tree.join _ t3.right.right.right q3RRRL q3RRRR
private theorem q3RR : Tree.test via3 t3.right.right = true := Tree.join _ t3.right.right q3RRL q3RRR
private theorem q3R : Tree.test via3 t3.right = true := Tree.join _ t3.right q3RL q3RR
private theorem root3 : Tree.test via3 t3 = true := Tree.join _ t3 q3L q3R

theorem q3 : Tree.test a3 t3 = true := by
  rw [← via3_eq]
  exact root3

#print axioms via3_eq
#print axioms q3
end Alias29.Integer.Recover.Load20.Closed
end

import Uniform2754Load20Stage1Closed2752
import Alias29Check20C

/-! Shrink2752.md, S with no added traversal certificate. -/
noncomputable section
namespace Alias29.Integer.Recover.Load20.Closed
set_option autoImplicit false
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000

theorem w1 : Tree.test b1 z1 = true := by decide +kernel
theorem V1 : v1 = uniform 16 20 1 := cached _ _ _ w1 B1
theorem C1 : c1 = phase 16 20 1 := cached _ _ _ q1 A1
theorem A2 : a2 = phase 16 20 2 := phaseNext 16 20 1 _ _ V1 C1
#print axioms w1
#print axioms V1
#print axioms C1
#print axioms A2

def via2 := EarlyReuse.filtered (2^21) Alias29Check20.t2 a2

theorem via2_eq : via2 = a2 :=
  EarlyReuse.transport (u := 16) (q := 20) (d := 2) (by decide) A2 Alias29Check20.A2 Alias29Check20.q2

private theorem q2LLLLLL : Tree.test via2 t2.left.left.left.left.left.left = true := by decide +kernel
private theorem q2LLLLLR : Tree.test via2 t2.left.left.left.left.left.right = true := by decide +kernel
private theorem q2LLLLL : Tree.test via2 t2.left.left.left.left.left = true := Tree.join _ t2.left.left.left.left.left q2LLLLLL q2LLLLLR
private theorem q2LLLLRL : Tree.test via2 t2.left.left.left.left.right.left = true := by decide +kernel
private theorem q2LLLLRR : Tree.test via2 t2.left.left.left.left.right.right = true := by decide +kernel
private theorem q2LLLLR : Tree.test via2 t2.left.left.left.left.right = true := Tree.join _ t2.left.left.left.left.right q2LLLLRL q2LLLLRR
private theorem q2LLLL : Tree.test via2 t2.left.left.left.left = true := Tree.join _ t2.left.left.left.left q2LLLLL q2LLLLR
private theorem q2LLLRLL : Tree.test via2 t2.left.left.left.right.left.left = true := by decide +kernel
private theorem q2LLLRLR : Tree.test via2 t2.left.left.left.right.left.right = true := by decide +kernel
private theorem q2LLLRL : Tree.test via2 t2.left.left.left.right.left = true := Tree.join _ t2.left.left.left.right.left q2LLLRLL q2LLLRLR
private theorem q2LLLRRL : Tree.test via2 t2.left.left.left.right.right.left = true := by decide +kernel
private theorem q2LLLRRR : Tree.test via2 t2.left.left.left.right.right.right = true := by decide +kernel
private theorem q2LLLRR : Tree.test via2 t2.left.left.left.right.right = true := Tree.join _ t2.left.left.left.right.right q2LLLRRL q2LLLRRR
private theorem q2LLLR : Tree.test via2 t2.left.left.left.right = true := Tree.join _ t2.left.left.left.right q2LLLRL q2LLLRR
private theorem q2LLL : Tree.test via2 t2.left.left.left = true := Tree.join _ t2.left.left.left q2LLLL q2LLLR
private theorem q2LLRLLL : Tree.test via2 t2.left.left.right.left.left.left = true := by decide +kernel
private theorem q2LLRLLR : Tree.test via2 t2.left.left.right.left.left.right = true := by decide +kernel
private theorem q2LLRLL : Tree.test via2 t2.left.left.right.left.left = true := Tree.join _ t2.left.left.right.left.left q2LLRLLL q2LLRLLR
private theorem q2LLRLRL : Tree.test via2 t2.left.left.right.left.right.left = true := by decide +kernel
private theorem q2LLRLRR : Tree.test via2 t2.left.left.right.left.right.right = true := by decide +kernel
private theorem q2LLRLR : Tree.test via2 t2.left.left.right.left.right = true := Tree.join _ t2.left.left.right.left.right q2LLRLRL q2LLRLRR
private theorem q2LLRL : Tree.test via2 t2.left.left.right.left = true := Tree.join _ t2.left.left.right.left q2LLRLL q2LLRLR
private theorem q2LLRRLL : Tree.test via2 t2.left.left.right.right.left.left = true := by decide +kernel
private theorem q2LLRRLR : Tree.test via2 t2.left.left.right.right.left.right = true := by decide +kernel
private theorem q2LLRRL : Tree.test via2 t2.left.left.right.right.left = true := Tree.join _ t2.left.left.right.right.left q2LLRRLL q2LLRRLR
private theorem q2LLRRRL : Tree.test via2 t2.left.left.right.right.right.left = true := by decide +kernel
private theorem q2LLRRRR : Tree.test via2 t2.left.left.right.right.right.right = true := by decide +kernel
private theorem q2LLRRR : Tree.test via2 t2.left.left.right.right.right = true := Tree.join _ t2.left.left.right.right.right q2LLRRRL q2LLRRRR
private theorem q2LLRR : Tree.test via2 t2.left.left.right.right = true := Tree.join _ t2.left.left.right.right q2LLRRL q2LLRRR
private theorem q2LLR : Tree.test via2 t2.left.left.right = true := Tree.join _ t2.left.left.right q2LLRL q2LLRR
private theorem q2LL : Tree.test via2 t2.left.left = true := Tree.join _ t2.left.left q2LLL q2LLR
private theorem q2LRLLLL : Tree.test via2 t2.left.right.left.left.left.left = true := by decide +kernel
private theorem q2LRLLLR : Tree.test via2 t2.left.right.left.left.left.right = true := by decide +kernel
private theorem q2LRLLL : Tree.test via2 t2.left.right.left.left.left = true := Tree.join _ t2.left.right.left.left.left q2LRLLLL q2LRLLLR
private theorem q2LRLLRL : Tree.test via2 t2.left.right.left.left.right.left = true := by decide +kernel
private theorem q2LRLLRR : Tree.test via2 t2.left.right.left.left.right.right = true := by decide +kernel
private theorem q2LRLLR : Tree.test via2 t2.left.right.left.left.right = true := Tree.join _ t2.left.right.left.left.right q2LRLLRL q2LRLLRR
private theorem q2LRLL : Tree.test via2 t2.left.right.left.left = true := Tree.join _ t2.left.right.left.left q2LRLLL q2LRLLR
private theorem q2LRLRLL : Tree.test via2 t2.left.right.left.right.left.left = true := by decide +kernel
private theorem q2LRLRLR : Tree.test via2 t2.left.right.left.right.left.right = true := by decide +kernel
private theorem q2LRLRL : Tree.test via2 t2.left.right.left.right.left = true := Tree.join _ t2.left.right.left.right.left q2LRLRLL q2LRLRLR
private theorem q2LRLRRL : Tree.test via2 t2.left.right.left.right.right.left = true := by decide +kernel
private theorem q2LRLRRR : Tree.test via2 t2.left.right.left.right.right.right = true := by decide +kernel
private theorem q2LRLRR : Tree.test via2 t2.left.right.left.right.right = true := Tree.join _ t2.left.right.left.right.right q2LRLRRL q2LRLRRR
private theorem q2LRLR : Tree.test via2 t2.left.right.left.right = true := Tree.join _ t2.left.right.left.right q2LRLRL q2LRLRR
private theorem q2LRL : Tree.test via2 t2.left.right.left = true := Tree.join _ t2.left.right.left q2LRLL q2LRLR
private theorem q2LRRLLL : Tree.test via2 t2.left.right.right.left.left.left = true := by decide +kernel
private theorem q2LRRLLR : Tree.test via2 t2.left.right.right.left.left.right = true := by decide +kernel
private theorem q2LRRLL : Tree.test via2 t2.left.right.right.left.left = true := Tree.join _ t2.left.right.right.left.left q2LRRLLL q2LRRLLR
private theorem q2LRRLRL : Tree.test via2 t2.left.right.right.left.right.left = true := by decide +kernel
private theorem q2LRRLRR : Tree.test via2 t2.left.right.right.left.right.right = true := by decide +kernel
private theorem q2LRRLR : Tree.test via2 t2.left.right.right.left.right = true := Tree.join _ t2.left.right.right.left.right q2LRRLRL q2LRRLRR
private theorem q2LRRL : Tree.test via2 t2.left.right.right.left = true := Tree.join _ t2.left.right.right.left q2LRRLL q2LRRLR
private theorem q2LRRRLL : Tree.test via2 t2.left.right.right.right.left.left = true := by decide +kernel
private theorem q2LRRRLR : Tree.test via2 t2.left.right.right.right.left.right = true := by decide +kernel
private theorem q2LRRRL : Tree.test via2 t2.left.right.right.right.left = true := Tree.join _ t2.left.right.right.right.left q2LRRRLL q2LRRRLR
private theorem q2LRRRRL : Tree.test via2 t2.left.right.right.right.right.left = true := by decide +kernel
private theorem q2LRRRRR : Tree.test via2 t2.left.right.right.right.right.right = true := by decide +kernel
private theorem q2LRRRR : Tree.test via2 t2.left.right.right.right.right = true := Tree.join _ t2.left.right.right.right.right q2LRRRRL q2LRRRRR
private theorem q2LRRR : Tree.test via2 t2.left.right.right.right = true := Tree.join _ t2.left.right.right.right q2LRRRL q2LRRRR
private theorem q2LRR : Tree.test via2 t2.left.right.right = true := Tree.join _ t2.left.right.right q2LRRL q2LRRR
private theorem q2LR : Tree.test via2 t2.left.right = true := Tree.join _ t2.left.right q2LRL q2LRR
private theorem q2L : Tree.test via2 t2.left = true := Tree.join _ t2.left q2LL q2LR
private theorem q2RLLLLL : Tree.test via2 t2.right.left.left.left.left.left = true := by decide +kernel
private theorem q2RLLLLR : Tree.test via2 t2.right.left.left.left.left.right = true := by decide +kernel
private theorem q2RLLLL : Tree.test via2 t2.right.left.left.left.left = true := Tree.join _ t2.right.left.left.left.left q2RLLLLL q2RLLLLR
private theorem q2RLLLRL : Tree.test via2 t2.right.left.left.left.right.left = true := by decide +kernel
private theorem q2RLLLRR : Tree.test via2 t2.right.left.left.left.right.right = true := by decide +kernel
private theorem q2RLLLR : Tree.test via2 t2.right.left.left.left.right = true := Tree.join _ t2.right.left.left.left.right q2RLLLRL q2RLLLRR
private theorem q2RLLL : Tree.test via2 t2.right.left.left.left = true := Tree.join _ t2.right.left.left.left q2RLLLL q2RLLLR
private theorem q2RLLRLL : Tree.test via2 t2.right.left.left.right.left.left = true := by decide +kernel
private theorem q2RLLRLR : Tree.test via2 t2.right.left.left.right.left.right = true := by decide +kernel
private theorem q2RLLRL : Tree.test via2 t2.right.left.left.right.left = true := Tree.join _ t2.right.left.left.right.left q2RLLRLL q2RLLRLR
private theorem q2RLLRRL : Tree.test via2 t2.right.left.left.right.right.left = true := by decide +kernel
private theorem q2RLLRRR : Tree.test via2 t2.right.left.left.right.right.right = true := by decide +kernel
private theorem q2RLLRR : Tree.test via2 t2.right.left.left.right.right = true := Tree.join _ t2.right.left.left.right.right q2RLLRRL q2RLLRRR
private theorem q2RLLR : Tree.test via2 t2.right.left.left.right = true := Tree.join _ t2.right.left.left.right q2RLLRL q2RLLRR
private theorem q2RLL : Tree.test via2 t2.right.left.left = true := Tree.join _ t2.right.left.left q2RLLL q2RLLR
private theorem q2RLRLLL : Tree.test via2 t2.right.left.right.left.left.left = true := by decide +kernel
private theorem q2RLRLLR : Tree.test via2 t2.right.left.right.left.left.right = true := by decide +kernel
private theorem q2RLRLL : Tree.test via2 t2.right.left.right.left.left = true := Tree.join _ t2.right.left.right.left.left q2RLRLLL q2RLRLLR
private theorem q2RLRLRL : Tree.test via2 t2.right.left.right.left.right.left = true := by decide +kernel
private theorem q2RLRLRR : Tree.test via2 t2.right.left.right.left.right.right = true := by decide +kernel
private theorem q2RLRLR : Tree.test via2 t2.right.left.right.left.right = true := Tree.join _ t2.right.left.right.left.right q2RLRLRL q2RLRLRR
private theorem q2RLRL : Tree.test via2 t2.right.left.right.left = true := Tree.join _ t2.right.left.right.left q2RLRLL q2RLRLR
private theorem q2RLRRLL : Tree.test via2 t2.right.left.right.right.left.left = true := by decide +kernel
private theorem q2RLRRLR : Tree.test via2 t2.right.left.right.right.left.right = true := by decide +kernel
private theorem q2RLRRL : Tree.test via2 t2.right.left.right.right.left = true := Tree.join _ t2.right.left.right.right.left q2RLRRLL q2RLRRLR
private theorem q2RLRRRL : Tree.test via2 t2.right.left.right.right.right.left = true := by decide +kernel
private theorem q2RLRRRR : Tree.test via2 t2.right.left.right.right.right.right = true := by decide +kernel
private theorem q2RLRRR : Tree.test via2 t2.right.left.right.right.right = true := Tree.join _ t2.right.left.right.right.right q2RLRRRL q2RLRRRR
private theorem q2RLRR : Tree.test via2 t2.right.left.right.right = true := Tree.join _ t2.right.left.right.right q2RLRRL q2RLRRR
private theorem q2RLR : Tree.test via2 t2.right.left.right = true := Tree.join _ t2.right.left.right q2RLRL q2RLRR
private theorem q2RL : Tree.test via2 t2.right.left = true := Tree.join _ t2.right.left q2RLL q2RLR
private theorem q2RRLLLL : Tree.test via2 t2.right.right.left.left.left.left = true := by decide +kernel
private theorem q2RRLLLR : Tree.test via2 t2.right.right.left.left.left.right = true := by decide +kernel
private theorem q2RRLLL : Tree.test via2 t2.right.right.left.left.left = true := Tree.join _ t2.right.right.left.left.left q2RRLLLL q2RRLLLR
private theorem q2RRLLRL : Tree.test via2 t2.right.right.left.left.right.left = true := by decide +kernel
private theorem q2RRLLRR : Tree.test via2 t2.right.right.left.left.right.right = true := by decide +kernel
private theorem q2RRLLR : Tree.test via2 t2.right.right.left.left.right = true := Tree.join _ t2.right.right.left.left.right q2RRLLRL q2RRLLRR
private theorem q2RRLL : Tree.test via2 t2.right.right.left.left = true := Tree.join _ t2.right.right.left.left q2RRLLL q2RRLLR
private theorem q2RRLRLL : Tree.test via2 t2.right.right.left.right.left.left = true := by decide +kernel
private theorem q2RRLRLR : Tree.test via2 t2.right.right.left.right.left.right = true := by decide +kernel
private theorem q2RRLRL : Tree.test via2 t2.right.right.left.right.left = true := Tree.join _ t2.right.right.left.right.left q2RRLRLL q2RRLRLR
private theorem q2RRLRRL : Tree.test via2 t2.right.right.left.right.right.left = true := by decide +kernel
private theorem q2RRLRRR : Tree.test via2 t2.right.right.left.right.right.right = true := by decide +kernel
private theorem q2RRLRR : Tree.test via2 t2.right.right.left.right.right = true := Tree.join _ t2.right.right.left.right.right q2RRLRRL q2RRLRRR
private theorem q2RRLR : Tree.test via2 t2.right.right.left.right = true := Tree.join _ t2.right.right.left.right q2RRLRL q2RRLRR
private theorem q2RRL : Tree.test via2 t2.right.right.left = true := Tree.join _ t2.right.right.left q2RRLL q2RRLR
private theorem q2RRRLLL : Tree.test via2 t2.right.right.right.left.left.left = true := by decide +kernel
private theorem q2RRRLLR : Tree.test via2 t2.right.right.right.left.left.right = true := by decide +kernel
private theorem q2RRRLL : Tree.test via2 t2.right.right.right.left.left = true := Tree.join _ t2.right.right.right.left.left q2RRRLLL q2RRRLLR
private theorem q2RRRLRL : Tree.test via2 t2.right.right.right.left.right.left = true := by decide +kernel
private theorem q2RRRLRR : Tree.test via2 t2.right.right.right.left.right.right = true := by decide +kernel
private theorem q2RRRLR : Tree.test via2 t2.right.right.right.left.right = true := Tree.join _ t2.right.right.right.left.right q2RRRLRL q2RRRLRR
private theorem q2RRRL : Tree.test via2 t2.right.right.right.left = true := Tree.join _ t2.right.right.right.left q2RRRLL q2RRRLR
private theorem q2RRRRLL : Tree.test via2 t2.right.right.right.right.left.left = true := by decide +kernel
private theorem q2RRRRLR : Tree.test via2 t2.right.right.right.right.left.right = true := by decide +kernel
private theorem q2RRRRL : Tree.test via2 t2.right.right.right.right.left = true := Tree.join _ t2.right.right.right.right.left q2RRRRLL q2RRRRLR
private theorem q2RRRRRL : Tree.test via2 t2.right.right.right.right.right.left = true := by decide +kernel
private theorem q2RRRRRR : Tree.test via2 t2.right.right.right.right.right.right = true := by decide +kernel
private theorem q2RRRRR : Tree.test via2 t2.right.right.right.right.right = true := Tree.join _ t2.right.right.right.right.right q2RRRRRL q2RRRRRR
private theorem q2RRRR : Tree.test via2 t2.right.right.right.right = true := Tree.join _ t2.right.right.right.right q2RRRRL q2RRRRR
private theorem q2RRR : Tree.test via2 t2.right.right.right = true := Tree.join _ t2.right.right.right q2RRRL q2RRRR
private theorem q2RR : Tree.test via2 t2.right.right = true := Tree.join _ t2.right.right q2RRL q2RRR
private theorem q2R : Tree.test via2 t2.right = true := Tree.join _ t2.right q2RL q2RR
private theorem root2 : Tree.test via2 t2 = true := Tree.join _ t2 q2L q2R

theorem q2 : Tree.test a2 t2 = true := by
  rw [← via2_eq]
  exact root2

#print axioms via2_eq
#print axioms q2
end Alias29.Integer.Recover.Load20.Closed
end

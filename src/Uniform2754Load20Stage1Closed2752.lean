import Uniform2754Load20Defs
import ShrinkEarlyReuse2752
import Alias29Check20B

/-! Shrink2752.md, S with no added traversal certificate. -/
noncomputable section
namespace Alias29.Integer.Recover.Load20.Closed
set_option autoImplicit false
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000


def via1 := EarlyReuse.filtered (2^22) Alias29Check20.t1 a1

theorem via1_eq : via1 = a1 :=
  EarlyReuse.transport (u := 16) (q := 20) (d := 1) (by decide) A1 Alias29Check20.A1 Alias29Check20.q1

private theorem q1LLLLLL : Tree.test via1 t1.left.left.left.left.left.left = true := by decide +kernel
private theorem q1LLLLLR : Tree.test via1 t1.left.left.left.left.left.right = true := by decide +kernel
private theorem q1LLLLL : Tree.test via1 t1.left.left.left.left.left = true := Tree.join _ t1.left.left.left.left.left q1LLLLLL q1LLLLLR
private theorem q1LLLLRL : Tree.test via1 t1.left.left.left.left.right.left = true := by decide +kernel
private theorem q1LLLLRR : Tree.test via1 t1.left.left.left.left.right.right = true := by decide +kernel
private theorem q1LLLLR : Tree.test via1 t1.left.left.left.left.right = true := Tree.join _ t1.left.left.left.left.right q1LLLLRL q1LLLLRR
private theorem q1LLLL : Tree.test via1 t1.left.left.left.left = true := Tree.join _ t1.left.left.left.left q1LLLLL q1LLLLR
private theorem q1LLLRLL : Tree.test via1 t1.left.left.left.right.left.left = true := by decide +kernel
private theorem q1LLLRLR : Tree.test via1 t1.left.left.left.right.left.right = true := by decide +kernel
private theorem q1LLLRL : Tree.test via1 t1.left.left.left.right.left = true := Tree.join _ t1.left.left.left.right.left q1LLLRLL q1LLLRLR
private theorem q1LLLRRL : Tree.test via1 t1.left.left.left.right.right.left = true := by decide +kernel
private theorem q1LLLRRR : Tree.test via1 t1.left.left.left.right.right.right = true := by decide +kernel
private theorem q1LLLRR : Tree.test via1 t1.left.left.left.right.right = true := Tree.join _ t1.left.left.left.right.right q1LLLRRL q1LLLRRR
private theorem q1LLLR : Tree.test via1 t1.left.left.left.right = true := Tree.join _ t1.left.left.left.right q1LLLRL q1LLLRR
private theorem q1LLL : Tree.test via1 t1.left.left.left = true := Tree.join _ t1.left.left.left q1LLLL q1LLLR
private theorem q1LLRLLL : Tree.test via1 t1.left.left.right.left.left.left = true := by decide +kernel
private theorem q1LLRLLR : Tree.test via1 t1.left.left.right.left.left.right = true := by decide +kernel
private theorem q1LLRLL : Tree.test via1 t1.left.left.right.left.left = true := Tree.join _ t1.left.left.right.left.left q1LLRLLL q1LLRLLR
private theorem q1LLRLRL : Tree.test via1 t1.left.left.right.left.right.left = true := by decide +kernel
private theorem q1LLRLRR : Tree.test via1 t1.left.left.right.left.right.right = true := by decide +kernel
private theorem q1LLRLR : Tree.test via1 t1.left.left.right.left.right = true := Tree.join _ t1.left.left.right.left.right q1LLRLRL q1LLRLRR
private theorem q1LLRL : Tree.test via1 t1.left.left.right.left = true := Tree.join _ t1.left.left.right.left q1LLRLL q1LLRLR
private theorem q1LLRRLL : Tree.test via1 t1.left.left.right.right.left.left = true := by decide +kernel
private theorem q1LLRRLR : Tree.test via1 t1.left.left.right.right.left.right = true := by decide +kernel
private theorem q1LLRRL : Tree.test via1 t1.left.left.right.right.left = true := Tree.join _ t1.left.left.right.right.left q1LLRRLL q1LLRRLR
private theorem q1LLRRRL : Tree.test via1 t1.left.left.right.right.right.left = true := by decide +kernel
private theorem q1LLRRRR : Tree.test via1 t1.left.left.right.right.right.right = true := by decide +kernel
private theorem q1LLRRR : Tree.test via1 t1.left.left.right.right.right = true := Tree.join _ t1.left.left.right.right.right q1LLRRRL q1LLRRRR
private theorem q1LLRR : Tree.test via1 t1.left.left.right.right = true := Tree.join _ t1.left.left.right.right q1LLRRL q1LLRRR
private theorem q1LLR : Tree.test via1 t1.left.left.right = true := Tree.join _ t1.left.left.right q1LLRL q1LLRR
private theorem q1LL : Tree.test via1 t1.left.left = true := Tree.join _ t1.left.left q1LLL q1LLR
private theorem q1LRLLLL : Tree.test via1 t1.left.right.left.left.left.left = true := by decide +kernel
private theorem q1LRLLLR : Tree.test via1 t1.left.right.left.left.left.right = true := by decide +kernel
private theorem q1LRLLL : Tree.test via1 t1.left.right.left.left.left = true := Tree.join _ t1.left.right.left.left.left q1LRLLLL q1LRLLLR
private theorem q1LRLLRL : Tree.test via1 t1.left.right.left.left.right.left = true := by decide +kernel
private theorem q1LRLLRR : Tree.test via1 t1.left.right.left.left.right.right = true := by decide +kernel
private theorem q1LRLLR : Tree.test via1 t1.left.right.left.left.right = true := Tree.join _ t1.left.right.left.left.right q1LRLLRL q1LRLLRR
private theorem q1LRLL : Tree.test via1 t1.left.right.left.left = true := Tree.join _ t1.left.right.left.left q1LRLLL q1LRLLR
private theorem q1LRLRLL : Tree.test via1 t1.left.right.left.right.left.left = true := by decide +kernel
private theorem q1LRLRLR : Tree.test via1 t1.left.right.left.right.left.right = true := by decide +kernel
private theorem q1LRLRL : Tree.test via1 t1.left.right.left.right.left = true := Tree.join _ t1.left.right.left.right.left q1LRLRLL q1LRLRLR
private theorem q1LRLRRL : Tree.test via1 t1.left.right.left.right.right.left = true := by decide +kernel
private theorem q1LRLRRR : Tree.test via1 t1.left.right.left.right.right.right = true := by decide +kernel
private theorem q1LRLRR : Tree.test via1 t1.left.right.left.right.right = true := Tree.join _ t1.left.right.left.right.right q1LRLRRL q1LRLRRR
private theorem q1LRLR : Tree.test via1 t1.left.right.left.right = true := Tree.join _ t1.left.right.left.right q1LRLRL q1LRLRR
private theorem q1LRL : Tree.test via1 t1.left.right.left = true := Tree.join _ t1.left.right.left q1LRLL q1LRLR
private theorem q1LRRLLL : Tree.test via1 t1.left.right.right.left.left.left = true := by decide +kernel
private theorem q1LRRLLR : Tree.test via1 t1.left.right.right.left.left.right = true := by decide +kernel
private theorem q1LRRLL : Tree.test via1 t1.left.right.right.left.left = true := Tree.join _ t1.left.right.right.left.left q1LRRLLL q1LRRLLR
private theorem q1LRRLRL : Tree.test via1 t1.left.right.right.left.right.left = true := by decide +kernel
private theorem q1LRRLRR : Tree.test via1 t1.left.right.right.left.right.right = true := by decide +kernel
private theorem q1LRRLR : Tree.test via1 t1.left.right.right.left.right = true := Tree.join _ t1.left.right.right.left.right q1LRRLRL q1LRRLRR
private theorem q1LRRL : Tree.test via1 t1.left.right.right.left = true := Tree.join _ t1.left.right.right.left q1LRRLL q1LRRLR
private theorem q1LRRRLL : Tree.test via1 t1.left.right.right.right.left.left = true := by decide +kernel
private theorem q1LRRRLR : Tree.test via1 t1.left.right.right.right.left.right = true := by decide +kernel
private theorem q1LRRRL : Tree.test via1 t1.left.right.right.right.left = true := Tree.join _ t1.left.right.right.right.left q1LRRRLL q1LRRRLR
private theorem q1LRRRRL : Tree.test via1 t1.left.right.right.right.right.left = true := by decide +kernel
private theorem q1LRRRRR : Tree.test via1 t1.left.right.right.right.right.right = true := by decide +kernel
private theorem q1LRRRR : Tree.test via1 t1.left.right.right.right.right = true := Tree.join _ t1.left.right.right.right.right q1LRRRRL q1LRRRRR
private theorem q1LRRR : Tree.test via1 t1.left.right.right.right = true := Tree.join _ t1.left.right.right.right q1LRRRL q1LRRRR
private theorem q1LRR : Tree.test via1 t1.left.right.right = true := Tree.join _ t1.left.right.right q1LRRL q1LRRR
private theorem q1LR : Tree.test via1 t1.left.right = true := Tree.join _ t1.left.right q1LRL q1LRR
private theorem q1L : Tree.test via1 t1.left = true := Tree.join _ t1.left q1LL q1LR
private theorem q1RLLLLL : Tree.test via1 t1.right.left.left.left.left.left = true := by decide +kernel
private theorem q1RLLLLR : Tree.test via1 t1.right.left.left.left.left.right = true := by decide +kernel
private theorem q1RLLLL : Tree.test via1 t1.right.left.left.left.left = true := Tree.join _ t1.right.left.left.left.left q1RLLLLL q1RLLLLR
private theorem q1RLLLRL : Tree.test via1 t1.right.left.left.left.right.left = true := by decide +kernel
private theorem q1RLLLRR : Tree.test via1 t1.right.left.left.left.right.right = true := by decide +kernel
private theorem q1RLLLR : Tree.test via1 t1.right.left.left.left.right = true := Tree.join _ t1.right.left.left.left.right q1RLLLRL q1RLLLRR
private theorem q1RLLL : Tree.test via1 t1.right.left.left.left = true := Tree.join _ t1.right.left.left.left q1RLLLL q1RLLLR
private theorem q1RLLRLL : Tree.test via1 t1.right.left.left.right.left.left = true := by decide +kernel
private theorem q1RLLRLR : Tree.test via1 t1.right.left.left.right.left.right = true := by decide +kernel
private theorem q1RLLRL : Tree.test via1 t1.right.left.left.right.left = true := Tree.join _ t1.right.left.left.right.left q1RLLRLL q1RLLRLR
private theorem q1RLLRRL : Tree.test via1 t1.right.left.left.right.right.left = true := by decide +kernel
private theorem q1RLLRRR : Tree.test via1 t1.right.left.left.right.right.right = true := by decide +kernel
private theorem q1RLLRR : Tree.test via1 t1.right.left.left.right.right = true := Tree.join _ t1.right.left.left.right.right q1RLLRRL q1RLLRRR
private theorem q1RLLR : Tree.test via1 t1.right.left.left.right = true := Tree.join _ t1.right.left.left.right q1RLLRL q1RLLRR
private theorem q1RLL : Tree.test via1 t1.right.left.left = true := Tree.join _ t1.right.left.left q1RLLL q1RLLR
private theorem q1RLRLLL : Tree.test via1 t1.right.left.right.left.left.left = true := by decide +kernel
private theorem q1RLRLLR : Tree.test via1 t1.right.left.right.left.left.right = true := by decide +kernel
private theorem q1RLRLL : Tree.test via1 t1.right.left.right.left.left = true := Tree.join _ t1.right.left.right.left.left q1RLRLLL q1RLRLLR
private theorem q1RLRLRL : Tree.test via1 t1.right.left.right.left.right.left = true := by decide +kernel
private theorem q1RLRLRR : Tree.test via1 t1.right.left.right.left.right.right = true := by decide +kernel
private theorem q1RLRLR : Tree.test via1 t1.right.left.right.left.right = true := Tree.join _ t1.right.left.right.left.right q1RLRLRL q1RLRLRR
private theorem q1RLRL : Tree.test via1 t1.right.left.right.left = true := Tree.join _ t1.right.left.right.left q1RLRLL q1RLRLR
private theorem q1RLRRLL : Tree.test via1 t1.right.left.right.right.left.left = true := by decide +kernel
private theorem q1RLRRLR : Tree.test via1 t1.right.left.right.right.left.right = true := by decide +kernel
private theorem q1RLRRL : Tree.test via1 t1.right.left.right.right.left = true := Tree.join _ t1.right.left.right.right.left q1RLRRLL q1RLRRLR
private theorem q1RLRRRL : Tree.test via1 t1.right.left.right.right.right.left = true := by decide +kernel
private theorem q1RLRRRR : Tree.test via1 t1.right.left.right.right.right.right = true := by decide +kernel
private theorem q1RLRRR : Tree.test via1 t1.right.left.right.right.right = true := Tree.join _ t1.right.left.right.right.right q1RLRRRL q1RLRRRR
private theorem q1RLRR : Tree.test via1 t1.right.left.right.right = true := Tree.join _ t1.right.left.right.right q1RLRRL q1RLRRR
private theorem q1RLR : Tree.test via1 t1.right.left.right = true := Tree.join _ t1.right.left.right q1RLRL q1RLRR
private theorem q1RL : Tree.test via1 t1.right.left = true := Tree.join _ t1.right.left q1RLL q1RLR
private theorem q1RRLLLL : Tree.test via1 t1.right.right.left.left.left.left = true := by decide +kernel
private theorem q1RRLLLR : Tree.test via1 t1.right.right.left.left.left.right = true := by decide +kernel
private theorem q1RRLLL : Tree.test via1 t1.right.right.left.left.left = true := Tree.join _ t1.right.right.left.left.left q1RRLLLL q1RRLLLR
private theorem q1RRLLRL : Tree.test via1 t1.right.right.left.left.right.left = true := by decide +kernel
private theorem q1RRLLRR : Tree.test via1 t1.right.right.left.left.right.right = true := by decide +kernel
private theorem q1RRLLR : Tree.test via1 t1.right.right.left.left.right = true := Tree.join _ t1.right.right.left.left.right q1RRLLRL q1RRLLRR
private theorem q1RRLL : Tree.test via1 t1.right.right.left.left = true := Tree.join _ t1.right.right.left.left q1RRLLL q1RRLLR
private theorem q1RRLRLL : Tree.test via1 t1.right.right.left.right.left.left = true := by decide +kernel
private theorem q1RRLRLR : Tree.test via1 t1.right.right.left.right.left.right = true := by decide +kernel
private theorem q1RRLRL : Tree.test via1 t1.right.right.left.right.left = true := Tree.join _ t1.right.right.left.right.left q1RRLRLL q1RRLRLR
private theorem q1RRLRRL : Tree.test via1 t1.right.right.left.right.right.left = true := by decide +kernel
private theorem q1RRLRRR : Tree.test via1 t1.right.right.left.right.right.right = true := by decide +kernel
private theorem q1RRLRR : Tree.test via1 t1.right.right.left.right.right = true := Tree.join _ t1.right.right.left.right.right q1RRLRRL q1RRLRRR
private theorem q1RRLR : Tree.test via1 t1.right.right.left.right = true := Tree.join _ t1.right.right.left.right q1RRLRL q1RRLRR
private theorem q1RRL : Tree.test via1 t1.right.right.left = true := Tree.join _ t1.right.right.left q1RRLL q1RRLR
private theorem q1RRRLLL : Tree.test via1 t1.right.right.right.left.left.left = true := by decide +kernel
private theorem q1RRRLLR : Tree.test via1 t1.right.right.right.left.left.right = true := by decide +kernel
private theorem q1RRRLL : Tree.test via1 t1.right.right.right.left.left = true := Tree.join _ t1.right.right.right.left.left q1RRRLLL q1RRRLLR
private theorem q1RRRLRL : Tree.test via1 t1.right.right.right.left.right.left = true := by decide +kernel
private theorem q1RRRLRR : Tree.test via1 t1.right.right.right.left.right.right = true := by decide +kernel
private theorem q1RRRLR : Tree.test via1 t1.right.right.right.left.right = true := Tree.join _ t1.right.right.right.left.right q1RRRLRL q1RRRLRR
private theorem q1RRRL : Tree.test via1 t1.right.right.right.left = true := Tree.join _ t1.right.right.right.left q1RRRLL q1RRRLR
private theorem q1RRRRLL : Tree.test via1 t1.right.right.right.right.left.left = true := by decide +kernel
private theorem q1RRRRLR : Tree.test via1 t1.right.right.right.right.left.right = true := by decide +kernel
private theorem q1RRRRL : Tree.test via1 t1.right.right.right.right.left = true := Tree.join _ t1.right.right.right.right.left q1RRRRLL q1RRRRLR
private theorem q1RRRRRL : Tree.test via1 t1.right.right.right.right.right.left = true := by decide +kernel
private theorem q1RRRRRR : Tree.test via1 t1.right.right.right.right.right.right = true := by decide +kernel
private theorem q1RRRRR : Tree.test via1 t1.right.right.right.right.right = true := Tree.join _ t1.right.right.right.right.right q1RRRRRL q1RRRRRR
private theorem q1RRRR : Tree.test via1 t1.right.right.right.right = true := Tree.join _ t1.right.right.right.right q1RRRRL q1RRRRR
private theorem q1RRR : Tree.test via1 t1.right.right.right = true := Tree.join _ t1.right.right.right q1RRRL q1RRRR
private theorem q1RR : Tree.test via1 t1.right.right = true := Tree.join _ t1.right.right q1RRL q1RRR
private theorem q1R : Tree.test via1 t1.right = true := Tree.join _ t1.right q1RL q1RR
private theorem root1 : Tree.test via1 t1 = true := Tree.join _ t1 q1L q1R

theorem q1 : Tree.test a1 t1 = true := by
  rw [← via1_eq]
  exact root1

#print axioms via1_eq
#print axioms q1
end Alias29.Integer.Recover.Load20.Closed
end

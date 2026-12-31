import JoinCost
import Whole
namespace Short2755.Primary.Grid.Join.Measure
open Windows Credit Coverage Shared ShrincsGolfCandidate.CodeW
set_option maxHeartbeats 5000000
noncomputable section
def scale : ℚ := acc * 2^127
theorem scale_pos : 0 < scale := by decide +kernel
def mean (es : List Entry) := (es.map fun e => e.weight * e.observed).sum
structure Inactive (w : Row) (r : Raw) : Prop where
 mean : (r.norm 0).m ≤ (part false w).m
 high : (r.norm 0).u ≤ (Flex.t w).u
 fire : (r.norm 0).f ≤ (Flex.t w).f
 heavy : 0 ≤ (r.norm 0).h ∧ (r.norm 0).h ≤ (r.norm 0).m
 lower : (r.norm 0).h ≤ Flex.payAll r
 path : acc*r.path (D .equal)*2^127 ≤ (part false w).h + (part false w).l
 variance : (r.norm 0).v ≤ (part false w).v
variable {w : Row} {r : Raw} (b : Inactive w r) (es : List Entry)
 (z : ℚ) (hz : 0 ≤ z) (first : mean es + z ≤ Flex.ratio * (part true w).m)
end
end Short2755.Primary.Grid.Join.Measure

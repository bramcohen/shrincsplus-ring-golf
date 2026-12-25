import Uniform2753Storage
import Uniform2753TopScan
namespace Uniform2753.Top
open ShrincsGolfCandidate.Match Uniform2753.Bridge.Tree.Levels.Storage
open Alias29.Shortage
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def bucketCount (b : ℕ) := if b = 6 then 56 else 2^b

theorem bucketBound (b : ℕ) (x : Node) : (label b x).val < bucketCount b := by
  by_cases h : b = 6
  · subst b
    simp only [label,bucketCount,if_pos,dif_pos]
    exact Nat.mod_lt _ (by decide)
  · rw [bucketCount, if_neg h]
    exact (label b x).isLt

def layout : Shp → Uniform2753.Bridge.Tree.Shape
  | .tip n => .leaf n
  | .join b t l r => .join (bucketCount b) (max l.cap r.cap) t (layout l) (layout r)

theorem topShape : fits h3 5 (layout root) = true := by decide +kernel
#print axioms bucketBound
#print axioms topShape
end Uniform2753.Top

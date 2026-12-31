import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part624 : List Row := (eval% (Slices.rows.drop 624).take 24)
def tab624 : Cache := build 5 part624
theorem tab624ok : tab624.valid :=
  build_valid 5 part624 (three part624 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab624ok
end Alias29.FastRows

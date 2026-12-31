import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part480 : List Row := (eval% (Slices.rows.drop 480).take 24)
def tab480 : Cache := build 5 part480
theorem tab480ok : tab480.valid :=
  build_valid 5 part480 (three part480 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab480ok
end Alias29.FastRows

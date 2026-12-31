import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part408 : List Row := (eval% (Slices.rows.drop 408).take 24)
def tab408 : Cache := build 5 part408
theorem tab408ok : tab408.valid :=
  build_valid 5 part408 (three part408 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab408ok
end Alias29.FastRows

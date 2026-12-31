import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part120 : List Row := (eval% (Slices.rows.drop 120).take 24)
def tab120 : Cache := build 5 part120
theorem tab120ok : tab120.valid :=
  build_valid 5 part120 (three part120 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab120ok
end Alias29.FastRows

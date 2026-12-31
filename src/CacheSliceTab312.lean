import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part312 : List Row := (eval% (Slices.rows.drop 312).take 24)
def tab312 : Cache := build 5 part312
theorem tab312ok : tab312.valid :=
  build_valid 5 part312 (three part312 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab312ok
end Alias29.FastRows

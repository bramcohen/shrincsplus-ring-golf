import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part72 : List Row := (eval% (Slices.rows.drop 72).take 24)
def tab72 : Cache := build 5 part72
theorem tab72ok : tab72.valid :=
  build_valid 5 part72 (three part72 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab72ok
end Alias29.FastRows

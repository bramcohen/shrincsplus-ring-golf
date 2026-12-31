import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part504 : List Row := (eval% (Slices.rows.drop 504).take 24)
def tab504 : Cache := build 5 part504
theorem tab504ok : tab504.valid :=
  build_valid 5 part504 (three part504 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab504ok
end Alias29.FastRows

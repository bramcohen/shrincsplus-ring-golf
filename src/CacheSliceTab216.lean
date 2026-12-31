import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part216 : List Row := (eval% (Slices.rows.drop 216).take 24)
def tab216 : Cache := build 5 part216
theorem tab216ok : tab216.valid :=
  build_valid 5 part216 (three part216 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab216ok
end Alias29.FastRows

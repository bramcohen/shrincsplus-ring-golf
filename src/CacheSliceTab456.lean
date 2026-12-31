import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part456 : List Row := (eval% (Slices.rows.drop 456).take 24)
def tab456 : Cache := build 5 part456
theorem tab456ok : tab456.valid :=
  build_valid 5 part456 (three part456 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab456ok
end Alias29.FastRows

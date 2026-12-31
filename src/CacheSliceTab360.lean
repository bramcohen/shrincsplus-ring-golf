import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part360 : List Row := (eval% (Slices.rows.drop 360).take 24)
def tab360 : Cache := build 5 part360
theorem tab360ok : tab360.valid :=
  build_valid 5 part360 (three part360 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab360ok
end Alias29.FastRows

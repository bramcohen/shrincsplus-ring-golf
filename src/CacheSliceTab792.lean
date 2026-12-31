import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part792 : List Row := (eval% (Slices.rows.drop 792).take 24)
def tab792 : Cache := build 5 part792
theorem tab792ok : tab792.valid :=
  build_valid 5 part792 (three part792 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab792ok
end Alias29.FastRows

import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part336 : List Row := (eval% (Slices.rows.drop 336).take 24)
def tab336 : Cache := build 5 part336
theorem tab336ok : tab336.valid :=
  build_valid 5 part336 (three part336 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab336ok
end Alias29.FastRows

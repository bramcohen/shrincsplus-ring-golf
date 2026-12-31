import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part168 : List Row := (eval% (Slices.rows.drop 168).take 24)
def tab168 : Cache := build 5 part168
theorem tab168ok : tab168.valid :=
  build_valid 5 part168 (three part168 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab168ok
end Alias29.FastRows

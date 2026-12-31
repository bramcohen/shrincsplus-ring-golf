import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part696 : List Row := (eval% (Slices.rows.drop 696).take 24)
def tab696 : Cache := build 5 part696
theorem tab696ok : tab696.valid :=
  build_valid 5 part696 (three part696 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab696ok
end Alias29.FastRows

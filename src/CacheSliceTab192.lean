import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part192 : List Row := (eval% (Slices.rows.drop 192).take 24)
def tab192 : Cache := build 5 part192
theorem tab192ok : tab192.valid :=
  build_valid 5 part192 (three part192 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab192ok
end Alias29.FastRows

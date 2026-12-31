import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part264 : List Row := (eval% (Slices.rows.drop 264).take 24)
def tab264 : Cache := build 5 part264
theorem tab264ok : tab264.valid :=
  build_valid 5 part264 (three part264 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab264ok
end Alias29.FastRows

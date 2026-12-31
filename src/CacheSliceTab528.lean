import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part528 : List Row := (eval% (Slices.rows.drop 528).take 24)
def tab528 : Cache := build 5 part528
theorem tab528ok : tab528.valid :=
  build_valid 5 part528 (three part528 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab528ok
end Alias29.FastRows

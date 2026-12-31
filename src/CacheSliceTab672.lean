import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part672 : List Row := (eval% (Slices.rows.drop 672).take 24)
def tab672 : Cache := build 5 part672
theorem tab672ok : tab672.valid :=
  build_valid 5 part672 (three part672 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab672ok
end Alias29.FastRows

import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part0 : List Row := (eval% (Slices.rows.drop 0).take 24)
def tab0 : Cache := build 5 part0
theorem tab0ok : tab0.valid :=
  build_valid 5 part0 (three part0 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab0ok
end Alias29.FastRows

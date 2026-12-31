import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part384 : List Row := (eval% (Slices.rows.drop 384).take 24)
def tab384 : Cache := build 5 part384
theorem tab384ok : tab384.valid :=
  build_valid 5 part384 (three part384 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab384ok
end Alias29.FastRows

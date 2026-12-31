import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part144 : List Row := (eval% (Slices.rows.drop 144).take 24)
def tab144 : Cache := build 5 part144
theorem tab144ok : tab144.valid :=
  build_valid 5 part144 (three part144 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab144ok
end Alias29.FastRows

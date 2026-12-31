import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part240 : List Row := (eval% (Slices.rows.drop 240).take 24)
def tab240 : Cache := build 5 part240
theorem tab240ok : tab240.valid :=
  build_valid 5 part240 (three part240 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab240ok
end Alias29.FastRows

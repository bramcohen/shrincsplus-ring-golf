import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part48 : List Row := (eval% (Slices.rows.drop 48).take 24)
def tab48 : Cache := build 5 part48
theorem tab48ok : tab48.valid :=
  build_valid 5 part48 (three part48 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab48ok
end Alias29.FastRows

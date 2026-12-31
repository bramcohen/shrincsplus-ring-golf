import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part600 : List Row := (eval% (Slices.rows.drop 600).take 24)
def tab600 : Cache := build 5 part600
theorem tab600ok : tab600.valid :=
  build_valid 5 part600 (three part600 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab600ok
end Alias29.FastRows

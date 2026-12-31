import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part288 : List Row := (eval% (Slices.rows.drop 288).take 24)
def tab288 : Cache := build 5 part288
theorem tab288ok : tab288.valid :=
  build_valid 5 part288 (three part288 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab288ok
end Alias29.FastRows

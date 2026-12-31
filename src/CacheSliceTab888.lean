import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part888 : List Row := (eval% (Slices.rows.drop 888).take 24)
def tab888 : Cache := build 5 part888
theorem tab888ok : tab888.valid :=
  build_valid 5 part888 (three part888 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab888ok
end Alias29.FastRows

import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part24 : List Row := (eval% (Slices.rows.drop 24).take 24)
def tab24 : Cache := build 5 part24
theorem tab24ok : tab24.valid :=
  build_valid 5 part24 (three part24 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab24ok
end Alias29.FastRows

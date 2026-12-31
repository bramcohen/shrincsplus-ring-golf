import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part960 : List Row := (eval% (Slices.rows.drop 960).take 24)
def tab960 : Cache := build 5 part960
theorem tab960ok : tab960.valid :=
  build_valid 5 part960 (three part960 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab960ok
end Alias29.FastRows

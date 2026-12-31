import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part648 : List Row := (eval% (Slices.rows.drop 648).take 24)
def tab648 : Cache := build 5 part648
theorem tab648ok : tab648.valid :=
  build_valid 5 part648 (three part648 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab648ok
end Alias29.FastRows

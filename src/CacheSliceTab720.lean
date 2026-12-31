import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part720 : List Row := (eval% (Slices.rows.drop 720).take 24)
def tab720 : Cache := build 5 part720
theorem tab720ok : tab720.valid :=
  build_valid 5 part720 (three part720 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab720ok
end Alias29.FastRows

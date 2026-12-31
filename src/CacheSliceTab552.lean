import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part552 : List Row := (eval% (Slices.rows.drop 552).take 24)
def tab552 : Cache := build 5 part552
theorem tab552ok : tab552.valid :=
  build_valid 5 part552 (three part552 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab552ok
end Alias29.FastRows

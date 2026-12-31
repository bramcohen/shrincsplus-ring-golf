import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part432 : List Row := (eval% (Slices.rows.drop 432).take 24)
def tab432 : Cache := build 5 part432
theorem tab432ok : tab432.valid :=
  build_valid 5 part432 (three part432 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab432ok
end Alias29.FastRows

import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part744 : List Row := (eval% (Slices.rows.drop 744).take 24)
def tab744 : Cache := build 5 part744
theorem tab744ok : tab744.valid :=
  build_valid 5 part744 (three part744 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab744ok
end Alias29.FastRows

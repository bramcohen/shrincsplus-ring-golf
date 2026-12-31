import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part936 : List Row := (eval% (Slices.rows.drop 936).take 24)
def tab936 : Cache := build 5 part936
theorem tab936ok : tab936.valid :=
  build_valid 5 part936 (three part936 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab936ok
end Alias29.FastRows

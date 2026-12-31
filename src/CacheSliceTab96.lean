import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part96 : List Row := (eval% (Slices.rows.drop 96).take 24)
def tab96 : Cache := build 5 part96
theorem tab96ok : tab96.valid :=
  build_valid 5 part96 (three part96 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab96ok
end Alias29.FastRows

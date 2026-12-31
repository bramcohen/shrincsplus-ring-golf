import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part576 : List Row := (eval% (Slices.rows.drop 576).take 24)
def tab576 : Cache := build 5 part576
theorem tab576ok : tab576.valid :=
  build_valid 5 part576 (three part576 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab576ok
end Alias29.FastRows

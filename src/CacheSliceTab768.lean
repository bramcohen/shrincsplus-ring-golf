import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part768 : List Row := (eval% (Slices.rows.drop 768).take 24)
def tab768 : Cache := build 5 part768
theorem tab768ok : tab768.valid :=
  build_valid 5 part768 (three part768 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab768ok
end Alias29.FastRows

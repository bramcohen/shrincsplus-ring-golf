import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part864 : List Row := (eval% (Slices.rows.drop 864).take 24)
def tab864 : Cache := build 5 part864
theorem tab864ok : tab864.valid :=
  build_valid 5 part864 (three part864 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab864ok
end Alias29.FastRows

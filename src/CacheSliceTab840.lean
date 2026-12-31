import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part840 : List Row := (eval% (Slices.rows.drop 840).take 24)
def tab840 : Cache := build 5 part840
theorem tab840ok : tab840.valid :=
  build_valid 5 part840 (three part840 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab840ok
end Alias29.FastRows

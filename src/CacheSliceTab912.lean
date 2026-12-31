import CacheSliceSource2752
namespace Alias29.FastRows
open Slices
set_option maxRecDepth 32000
set_option maxHeartbeats 360000000
set_option exponentiation.threshold 1300000
private def part912 : List Row := (eval% (Slices.rows.drop 912).take 24)
def tab912 : Cache := build 5 part912
theorem tab912ok : tab912.valid :=
  build_valid 5 part912 (three part912 (by decide +kernel) (by decide +kernel) (by decide +kernel))
#print axioms tab912ok
end Alias29.FastRows

import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet060_00 := trio 0x0 0x0 0x0
theorem packet060_00_ok : agrees 16 0 6 0 false false packet060_00 := by decide +kernel
def packet060_01 := trio 0x0 0x0 0x0
theorem packet060_01_ok : agrees 16 0 6 0 false true packet060_01 := by decide +kernel
def packet060_10 := trio 0x0 0x0 0x0
theorem packet060_10_ok : agrees 16 0 6 0 true false packet060_10 := by decide +kernel
def packet060_11 := trio 0x0 0x0 0x0
theorem packet060_11_ok : agrees 16 0 6 0 true true packet060_11 := by decide +kernel
def packet060 (i o : Bool) := if i then (if o then packet060_11 else packet060_10) else (if o then packet060_01 else packet060_00)
theorem packet060_ok (i o : Bool) : agrees 16 0 6 0 i o (packet060 i o) := by
  cases i <;> cases o
  · exact packet060_00_ok
  · exact packet060_01_ok
  · exact packet060_10_ok
  · exact packet060_11_ok
#print axioms packet060_ok
end Alias29.PairLite

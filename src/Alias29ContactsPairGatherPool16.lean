import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet160_00 := trio 0x0 0x0 0x0
theorem packet160_00_ok : agrees 16 1 6 0 false false packet160_00 := by decide +kernel
def packet160_01 := trio 0x0 0x0 0x0
theorem packet160_01_ok : agrees 16 1 6 0 false true packet160_01 := by decide +kernel
def packet160_10 := trio 0x0 0x0 0x0
theorem packet160_10_ok : agrees 16 1 6 0 true false packet160_10 := by decide +kernel
def packet160_11 := trio 0x0 0x0 0x0
theorem packet160_11_ok : agrees 16 1 6 0 true true packet160_11 := by decide +kernel
def packet160 (i o : Bool) := if i then (if o then packet160_11 else packet160_10) else (if o then packet160_01 else packet160_00)
theorem packet160_ok (i o : Bool) : agrees 16 1 6 0 i o (packet160 i o) := by
  cases i <;> cases o
  · exact packet160_00_ok
  · exact packet160_01_ok
  · exact packet160_10_ok
  · exact packet160_11_ok
#print axioms packet160_ok
end Alias29.PairLite

import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet260_00 := trio 0x0 0x0 0x0
theorem packet260_00_ok : agrees 32 1 6 0 false false packet260_00 := by decide +kernel
def packet260_01 := trio 0x0 0x0 0x0
theorem packet260_01_ok : agrees 32 1 6 0 false true packet260_01 := by decide +kernel
def packet260_10 := trio 0x0 0x0 0x0
theorem packet260_10_ok : agrees 32 1 6 0 true false packet260_10 := by decide +kernel
def packet260_11 := trio 0x0 0x0 0x0
theorem packet260_11_ok : agrees 32 1 6 0 true true packet260_11 := by decide +kernel
def packet260 (i o : Bool) := if i then (if o then packet260_11 else packet260_10) else (if o then packet260_01 else packet260_00)
theorem packet260_ok (i o : Bool) : agrees 32 1 6 0 i o (packet260 i o) := by
  cases i <;> cases o
  · exact packet260_00_ok
  · exact packet260_01_ok
  · exact packet260_10_ok
  · exact packet260_11_ok
#print axioms packet260_ok
end Alias29.PairLite

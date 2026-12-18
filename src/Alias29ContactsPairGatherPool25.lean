import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet250_00 := trio 0x0 0x0 0x0
theorem packet250_00_ok : agrees 32 1 5 0 false false packet250_00 := by decide +kernel
def packet250_01 := trio 0x0 0x0 0x0
theorem packet250_01_ok : agrees 32 1 5 0 false true packet250_01 := by decide +kernel
def packet250_10 := trio 0x0 0x0 0x0
theorem packet250_10_ok : agrees 32 1 5 0 true false packet250_10 := by decide +kernel
def packet250_11 := trio 0x0 0x0 0x0
theorem packet250_11_ok : agrees 32 1 5 0 true true packet250_11 := by decide +kernel
def packet250 (i o : Bool) := if i then (if o then packet250_11 else packet250_10) else (if o then packet250_01 else packet250_00)
theorem packet250_ok (i o : Bool) : agrees 32 1 5 0 i o (packet250 i o) := by
  cases i <;> cases o
  · exact packet250_00_ok
  · exact packet250_01_ok
  · exact packet250_10_ok
  · exact packet250_11_ok
def packet251_00 := trio 0x0 0x0 0x0
theorem packet251_00_ok : agrees 32 1 5 1 false false packet251_00 := by decide +kernel
def packet251_01 := trio 0x0 0x0 0x0
theorem packet251_01_ok : agrees 32 1 5 1 false true packet251_01 := by decide +kernel
def packet251_10 := trio 0x0 0x0 0x0
theorem packet251_10_ok : agrees 32 1 5 1 true false packet251_10 := by decide +kernel
def packet251_11 := trio 0x0 0x0 0x0
theorem packet251_11_ok : agrees 32 1 5 1 true true packet251_11 := by decide +kernel
def packet251 (i o : Bool) := if i then (if o then packet251_11 else packet251_10) else (if o then packet251_01 else packet251_00)
theorem packet251_ok (i o : Bool) : agrees 32 1 5 1 i o (packet251 i o) := by
  cases i <;> cases o
  · exact packet251_00_ok
  · exact packet251_01_ok
  · exact packet251_10_ok
  · exact packet251_11_ok
#print axioms packet251_ok
end Alias29.PairLite

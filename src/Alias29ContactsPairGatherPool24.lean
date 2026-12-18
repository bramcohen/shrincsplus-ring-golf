import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet240_00 := trio 0x0 0x0 0x0
theorem packet240_00_ok : agrees 32 1 4 0 false false packet240_00 := by decide +kernel
def packet240_01 := trio 0x0 0x0 0x0
theorem packet240_01_ok : agrees 32 1 4 0 false true packet240_01 := by decide +kernel
def packet240_10 := trio 0x0 0x0 0x0
theorem packet240_10_ok : agrees 32 1 4 0 true false packet240_10 := by decide +kernel
def packet240_11 := trio 0x0 0x0 0x0
theorem packet240_11_ok : agrees 32 1 4 0 true true packet240_11 := by decide +kernel
def packet240 (i o : Bool) := if i then (if o then packet240_11 else packet240_10) else (if o then packet240_01 else packet240_00)
theorem packet240_ok (i o : Bool) : agrees 32 1 4 0 i o (packet240 i o) := by
  cases i <;> cases o
  · exact packet240_00_ok
  · exact packet240_01_ok
  · exact packet240_10_ok
  · exact packet240_11_ok
def packet241_00 := trio 0x0 0x0 0x0
theorem packet241_00_ok : agrees 32 1 4 1 false false packet241_00 := by decide +kernel
def packet241_01 := trio 0x0 0x0 0x0
theorem packet241_01_ok : agrees 32 1 4 1 false true packet241_01 := by decide +kernel
def packet241_10 := trio 0x0 0x0 0x0
theorem packet241_10_ok : agrees 32 1 4 1 true false packet241_10 := by decide +kernel
def packet241_11 := trio 0x0 0x0 0x0
theorem packet241_11_ok : agrees 32 1 4 1 true true packet241_11 := by decide +kernel
def packet241 (i o : Bool) := if i then (if o then packet241_11 else packet241_10) else (if o then packet241_01 else packet241_00)
theorem packet241_ok (i o : Bool) : agrees 32 1 4 1 i o (packet241 i o) := by
  cases i <;> cases o
  · exact packet241_00_ok
  · exact packet241_01_ok
  · exact packet241_10_ok
  · exact packet241_11_ok
def packet242_00 := trio 0x0 0x0 0x0
theorem packet242_00_ok : agrees 32 1 4 2 false false packet242_00 := by decide +kernel
def packet242_01 := trio 0x0 0x0 0x0
theorem packet242_01_ok : agrees 32 1 4 2 false true packet242_01 := by decide +kernel
def packet242_10 := trio 0x0 0x0 0x0
theorem packet242_10_ok : agrees 32 1 4 2 true false packet242_10 := by decide +kernel
def packet242_11 := trio 0x0 0x0 0x0
theorem packet242_11_ok : agrees 32 1 4 2 true true packet242_11 := by decide +kernel
def packet242 (i o : Bool) := if i then (if o then packet242_11 else packet242_10) else (if o then packet242_01 else packet242_00)
theorem packet242_ok (i o : Bool) : agrees 32 1 4 2 i o (packet242 i o) := by
  cases i <;> cases o
  · exact packet242_00_ok
  · exact packet242_01_ok
  · exact packet242_10_ok
  · exact packet242_11_ok
#print axioms packet242_ok
end Alias29.PairLite

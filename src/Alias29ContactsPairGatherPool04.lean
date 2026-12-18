import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet040_00 := trio 0x0 0x0 0x0
theorem packet040_00_ok : agrees 16 0 4 0 false false packet040_00 := by decide +kernel
def packet040_01 := trio 0x0 0x0 0x0
theorem packet040_01_ok : agrees 16 0 4 0 false true packet040_01 := by decide +kernel
def packet040_10 := trio 0x0 0x0 0x0
theorem packet040_10_ok : agrees 16 0 4 0 true false packet040_10 := by decide +kernel
def packet040_11 := trio 0x0 0x0 0x0
theorem packet040_11_ok : agrees 16 0 4 0 true true packet040_11 := by decide +kernel
def packet040 (i o : Bool) := if i then (if o then packet040_11 else packet040_10) else (if o then packet040_01 else packet040_00)
theorem packet040_ok (i o : Bool) : agrees 16 0 4 0 i o (packet040 i o) := by
  cases i <;> cases o
  · exact packet040_00_ok
  · exact packet040_01_ok
  · exact packet040_10_ok
  · exact packet040_11_ok
def packet041_00 := trio 0x0 0x0 0x0
theorem packet041_00_ok : agrees 16 0 4 1 false false packet041_00 := by decide +kernel
def packet041_01 := trio 0x0 0x0 0x0
theorem packet041_01_ok : agrees 16 0 4 1 false true packet041_01 := by decide +kernel
def packet041_10 := trio 0x0 0x0 0x0
theorem packet041_10_ok : agrees 16 0 4 1 true false packet041_10 := by decide +kernel
def packet041_11 := trio 0x0 0x0 0x0
theorem packet041_11_ok : agrees 16 0 4 1 true true packet041_11 := by decide +kernel
def packet041 (i o : Bool) := if i then (if o then packet041_11 else packet041_10) else (if o then packet041_01 else packet041_00)
theorem packet041_ok (i o : Bool) : agrees 16 0 4 1 i o (packet041 i o) := by
  cases i <;> cases o
  · exact packet041_00_ok
  · exact packet041_01_ok
  · exact packet041_10_ok
  · exact packet041_11_ok
def packet042_00 := trio 0x0 0x0 0x0
theorem packet042_00_ok : agrees 16 0 4 2 false false packet042_00 := by decide +kernel
def packet042_01 := trio 0x0 0x0 0x0
theorem packet042_01_ok : agrees 16 0 4 2 false true packet042_01 := by decide +kernel
def packet042_10 := trio 0x0 0x0 0x0
theorem packet042_10_ok : agrees 16 0 4 2 true false packet042_10 := by decide +kernel
def packet042_11 := trio 0x0 0x0 0x0
theorem packet042_11_ok : agrees 16 0 4 2 true true packet042_11 := by decide +kernel
def packet042 (i o : Bool) := if i then (if o then packet042_11 else packet042_10) else (if o then packet042_01 else packet042_00)
theorem packet042_ok (i o : Bool) : agrees 16 0 4 2 i o (packet042 i o) := by
  cases i <;> cases o
  · exact packet042_00_ok
  · exact packet042_01_ok
  · exact packet042_10_ok
  · exact packet042_11_ok
#print axioms packet042_ok
end Alias29.PairLite

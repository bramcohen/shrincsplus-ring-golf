import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet230_00 := trio 0x0 0x0 0x0
theorem packet230_00_ok : agrees 32 1 3 0 false false packet230_00 := by decide +kernel
def packet230_01 := trio 0x0 0x0 0x0
theorem packet230_01_ok : agrees 32 1 3 0 false true packet230_01 := by decide +kernel
def packet230_10 := trio 0x0 0x0 0x0
theorem packet230_10_ok : agrees 32 1 3 0 true false packet230_10 := by decide +kernel
def packet230_11 := trio 0x0 0x0 0x0
theorem packet230_11_ok : agrees 32 1 3 0 true true packet230_11 := by decide +kernel
def packet230 (i o : Bool) := if i then (if o then packet230_11 else packet230_10) else (if o then packet230_01 else packet230_00)
theorem packet230_ok (i o : Bool) : agrees 32 1 3 0 i o (packet230 i o) := by
  cases i <;> cases o
  · exact packet230_00_ok
  · exact packet230_01_ok
  · exact packet230_10_ok
  · exact packet230_11_ok
def packet231_00 := trio 0x0 0x0 0x0
theorem packet231_00_ok : agrees 32 1 3 1 false false packet231_00 := by decide +kernel
def packet231_01 := trio 0x0 0x0 0x0
theorem packet231_01_ok : agrees 32 1 3 1 false true packet231_01 := by decide +kernel
def packet231_10 := trio 0x0 0x0 0x0
theorem packet231_10_ok : agrees 32 1 3 1 true false packet231_10 := by decide +kernel
def packet231_11 := trio 0x0 0x0 0x0
theorem packet231_11_ok : agrees 32 1 3 1 true true packet231_11 := by decide +kernel
def packet231 (i o : Bool) := if i then (if o then packet231_11 else packet231_10) else (if o then packet231_01 else packet231_00)
theorem packet231_ok (i o : Bool) : agrees 32 1 3 1 i o (packet231 i o) := by
  cases i <;> cases o
  · exact packet231_00_ok
  · exact packet231_01_ok
  · exact packet231_10_ok
  · exact packet231_11_ok
def packet232_00 := trio 0x0 0x0 0x0
theorem packet232_00_ok : agrees 32 1 3 2 false false packet232_00 := by decide +kernel
def packet232_01 := trio 0x0 0x0 0x0
theorem packet232_01_ok : agrees 32 1 3 2 false true packet232_01 := by decide +kernel
def packet232_10 := trio 0x0 0x0 0x0
theorem packet232_10_ok : agrees 32 1 3 2 true false packet232_10 := by decide +kernel
def packet232_11 := trio 0x0 0x0 0x0
theorem packet232_11_ok : agrees 32 1 3 2 true true packet232_11 := by decide +kernel
def packet232 (i o : Bool) := if i then (if o then packet232_11 else packet232_10) else (if o then packet232_01 else packet232_00)
theorem packet232_ok (i o : Bool) : agrees 32 1 3 2 i o (packet232 i o) := by
  cases i <;> cases o
  · exact packet232_00_ok
  · exact packet232_01_ok
  · exact packet232_10_ok
  · exact packet232_11_ok
def packet233_00 := trio 0x0 0x0 0x0
theorem packet233_00_ok : agrees 32 1 3 3 false false packet233_00 := by decide +kernel
def packet233_01 := trio 0x0 0x0 0x0
theorem packet233_01_ok : agrees 32 1 3 3 false true packet233_01 := by decide +kernel
def packet233_10 := trio 0x0 0x0 0x0
theorem packet233_10_ok : agrees 32 1 3 3 true false packet233_10 := by decide +kernel
def packet233_11 := trio 0x0 0x0 0x0
theorem packet233_11_ok : agrees 32 1 3 3 true true packet233_11 := by decide +kernel
def packet233 (i o : Bool) := if i then (if o then packet233_11 else packet233_10) else (if o then packet233_01 else packet233_00)
theorem packet233_ok (i o : Bool) : agrees 32 1 3 3 i o (packet233 i o) := by
  cases i <;> cases o
  · exact packet233_00_ok
  · exact packet233_01_ok
  · exact packet233_10_ok
  · exact packet233_11_ok
#print axioms packet233_ok
end Alias29.PairLite

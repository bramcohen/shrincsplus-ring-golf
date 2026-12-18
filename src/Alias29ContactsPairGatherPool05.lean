import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet050_00 := trio 0x0 0x0 0x0
theorem packet050_00_ok : agrees 16 0 5 0 false false packet050_00 := by decide +kernel
def packet050_01 := trio 0x0 0x0 0x0
theorem packet050_01_ok : agrees 16 0 5 0 false true packet050_01 := by decide +kernel
def packet050_10 := trio 0x0 0x0 0x0
theorem packet050_10_ok : agrees 16 0 5 0 true false packet050_10 := by decide +kernel
def packet050_11 := trio 0x0 0x0 0x0
theorem packet050_11_ok : agrees 16 0 5 0 true true packet050_11 := by decide +kernel
def packet050 (i o : Bool) := if i then (if o then packet050_11 else packet050_10) else (if o then packet050_01 else packet050_00)
theorem packet050_ok (i o : Bool) : agrees 16 0 5 0 i o (packet050 i o) := by
  cases i <;> cases o
  · exact packet050_00_ok
  · exact packet050_01_ok
  · exact packet050_10_ok
  · exact packet050_11_ok
def packet051_00 := trio 0x0 0x0 0x0
theorem packet051_00_ok : agrees 16 0 5 1 false false packet051_00 := by decide +kernel
def packet051_01 := trio 0x0 0x0 0x0
theorem packet051_01_ok : agrees 16 0 5 1 false true packet051_01 := by decide +kernel
def packet051_10 := trio 0x0 0x0 0x0
theorem packet051_10_ok : agrees 16 0 5 1 true false packet051_10 := by decide +kernel
def packet051_11 := trio 0x0 0x0 0x0
theorem packet051_11_ok : agrees 16 0 5 1 true true packet051_11 := by decide +kernel
def packet051 (i o : Bool) := if i then (if o then packet051_11 else packet051_10) else (if o then packet051_01 else packet051_00)
theorem packet051_ok (i o : Bool) : agrees 16 0 5 1 i o (packet051 i o) := by
  cases i <;> cases o
  · exact packet051_00_ok
  · exact packet051_01_ok
  · exact packet051_10_ok
  · exact packet051_11_ok
#print axioms packet051_ok
end Alias29.PairLite

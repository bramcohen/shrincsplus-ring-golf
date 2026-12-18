import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet030_00 := trio 0x0 0x0 0x0
theorem packet030_00_ok : agrees 16 0 3 0 false false packet030_00 := by decide +kernel
def packet030_01 := trio 0x0 0x0 0x0
theorem packet030_01_ok : agrees 16 0 3 0 false true packet030_01 := by decide +kernel
def packet030_10 := trio 0x0 0x0 0x0
theorem packet030_10_ok : agrees 16 0 3 0 true false packet030_10 := by decide +kernel
def packet030_11 := trio 0x0 0x0 0x0
theorem packet030_11_ok : agrees 16 0 3 0 true true packet030_11 := by decide +kernel
def packet030 (i o : Bool) := if i then (if o then packet030_11 else packet030_10) else (if o then packet030_01 else packet030_00)
theorem packet030_ok (i o : Bool) : agrees 16 0 3 0 i o (packet030 i o) := by
  cases i <;> cases o
  · exact packet030_00_ok
  · exact packet030_01_ok
  · exact packet030_10_ok
  · exact packet030_11_ok
def packet031_00 := trio 0x0 0x0 0x0
theorem packet031_00_ok : agrees 16 0 3 1 false false packet031_00 := by decide +kernel
def packet031_01 := trio 0x0 0x0 0x0
theorem packet031_01_ok : agrees 16 0 3 1 false true packet031_01 := by decide +kernel
def packet031_10 := trio 0x0 0x0 0x0
theorem packet031_10_ok : agrees 16 0 3 1 true false packet031_10 := by decide +kernel
def packet031_11 := trio 0x0 0x0 0x0
theorem packet031_11_ok : agrees 16 0 3 1 true true packet031_11 := by decide +kernel
def packet031 (i o : Bool) := if i then (if o then packet031_11 else packet031_10) else (if o then packet031_01 else packet031_00)
theorem packet031_ok (i o : Bool) : agrees 16 0 3 1 i o (packet031 i o) := by
  cases i <;> cases o
  · exact packet031_00_ok
  · exact packet031_01_ok
  · exact packet031_10_ok
  · exact packet031_11_ok
def packet032_00 := trio 0x0 0x0 0x0
theorem packet032_00_ok : agrees 16 0 3 2 false false packet032_00 := by decide +kernel
def packet032_01 := trio 0x0 0x0 0x0
theorem packet032_01_ok : agrees 16 0 3 2 false true packet032_01 := by decide +kernel
def packet032_10 := trio 0x0 0x0 0x0
theorem packet032_10_ok : agrees 16 0 3 2 true false packet032_10 := by decide +kernel
def packet032_11 := trio 0x0 0x0 0x0
theorem packet032_11_ok : agrees 16 0 3 2 true true packet032_11 := by decide +kernel
def packet032 (i o : Bool) := if i then (if o then packet032_11 else packet032_10) else (if o then packet032_01 else packet032_00)
theorem packet032_ok (i o : Bool) : agrees 16 0 3 2 i o (packet032 i o) := by
  cases i <;> cases o
  · exact packet032_00_ok
  · exact packet032_01_ok
  · exact packet032_10_ok
  · exact packet032_11_ok
def packet033_00 := trio 0x0 0x0 0x0
theorem packet033_00_ok : agrees 16 0 3 3 false false packet033_00 := by decide +kernel
def packet033_01 := trio 0x0 0x0 0x0
theorem packet033_01_ok : agrees 16 0 3 3 false true packet033_01 := by decide +kernel
def packet033_10 := trio 0x0 0x0 0x0
theorem packet033_10_ok : agrees 16 0 3 3 true false packet033_10 := by decide +kernel
def packet033_11 := trio 0x0 0x0 0x0
theorem packet033_11_ok : agrees 16 0 3 3 true true packet033_11 := by decide +kernel
def packet033 (i o : Bool) := if i then (if o then packet033_11 else packet033_10) else (if o then packet033_01 else packet033_00)
theorem packet033_ok (i o : Bool) : agrees 16 0 3 3 i o (packet033 i o) := by
  cases i <;> cases o
  · exact packet033_00_ok
  · exact packet033_01_ok
  · exact packet033_10_ok
  · exact packet033_11_ok
#print axioms packet033_ok
end Alias29.PairLite

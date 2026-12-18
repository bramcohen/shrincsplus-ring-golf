import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet130_00 := trio 0x0 0x0 0x0
theorem packet130_00_ok : agrees 16 1 3 0 false false packet130_00 := by decide +kernel
def packet130_01 := trio 0x0 0x0 0x0
theorem packet130_01_ok : agrees 16 1 3 0 false true packet130_01 := by decide +kernel
def packet130_10 := trio 0x0 0x0 0x0
theorem packet130_10_ok : agrees 16 1 3 0 true false packet130_10 := by decide +kernel
def packet130_11 := trio 0x0 0x0 0x0
theorem packet130_11_ok : agrees 16 1 3 0 true true packet130_11 := by decide +kernel
def packet130 (i o : Bool) := if i then (if o then packet130_11 else packet130_10) else (if o then packet130_01 else packet130_00)
theorem packet130_ok (i o : Bool) : agrees 16 1 3 0 i o (packet130 i o) := by
  cases i <;> cases o
  · exact packet130_00_ok
  · exact packet130_01_ok
  · exact packet130_10_ok
  · exact packet130_11_ok
def packet131_00 := trio 0x0 0x0 0x0
theorem packet131_00_ok : agrees 16 1 3 1 false false packet131_00 := by decide +kernel
def packet131_01 := trio 0x0 0x0 0x0
theorem packet131_01_ok : agrees 16 1 3 1 false true packet131_01 := by decide +kernel
def packet131_10 := trio 0x0 0x0 0x0
theorem packet131_10_ok : agrees 16 1 3 1 true false packet131_10 := by decide +kernel
def packet131_11 := trio 0x0 0x0 0x0
theorem packet131_11_ok : agrees 16 1 3 1 true true packet131_11 := by decide +kernel
def packet131 (i o : Bool) := if i then (if o then packet131_11 else packet131_10) else (if o then packet131_01 else packet131_00)
theorem packet131_ok (i o : Bool) : agrees 16 1 3 1 i o (packet131 i o) := by
  cases i <;> cases o
  · exact packet131_00_ok
  · exact packet131_01_ok
  · exact packet131_10_ok
  · exact packet131_11_ok
def packet132_00 := trio 0x0 0x0 0x0
theorem packet132_00_ok : agrees 16 1 3 2 false false packet132_00 := by decide +kernel
def packet132_01 := trio 0x0 0x0 0x0
theorem packet132_01_ok : agrees 16 1 3 2 false true packet132_01 := by decide +kernel
def packet132_10 := trio 0x0 0x0 0x0
theorem packet132_10_ok : agrees 16 1 3 2 true false packet132_10 := by decide +kernel
def packet132_11 := trio 0x0 0x0 0x0
theorem packet132_11_ok : agrees 16 1 3 2 true true packet132_11 := by decide +kernel
def packet132 (i o : Bool) := if i then (if o then packet132_11 else packet132_10) else (if o then packet132_01 else packet132_00)
theorem packet132_ok (i o : Bool) : agrees 16 1 3 2 i o (packet132 i o) := by
  cases i <;> cases o
  · exact packet132_00_ok
  · exact packet132_01_ok
  · exact packet132_10_ok
  · exact packet132_11_ok
def packet133_00 := trio 0x0 0x0 0x0
theorem packet133_00_ok : agrees 16 1 3 3 false false packet133_00 := by decide +kernel
def packet133_01 := trio 0x0 0x0 0x0
theorem packet133_01_ok : agrees 16 1 3 3 false true packet133_01 := by decide +kernel
def packet133_10 := trio 0x0 0x0 0x0
theorem packet133_10_ok : agrees 16 1 3 3 true false packet133_10 := by decide +kernel
def packet133_11 := trio 0x0 0x0 0x0
theorem packet133_11_ok : agrees 16 1 3 3 true true packet133_11 := by decide +kernel
def packet133 (i o : Bool) := if i then (if o then packet133_11 else packet133_10) else (if o then packet133_01 else packet133_00)
theorem packet133_ok (i o : Bool) : agrees 16 1 3 3 i o (packet133 i o) := by
  cases i <;> cases o
  · exact packet133_00_ok
  · exact packet133_01_ok
  · exact packet133_10_ok
  · exact packet133_11_ok
#print axioms packet133_ok
end Alias29.PairLite

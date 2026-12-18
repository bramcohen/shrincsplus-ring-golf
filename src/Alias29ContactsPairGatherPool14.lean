import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet140_00 := trio 0x0 0x0 0x0
theorem packet140_00_ok : agrees 16 1 4 0 false false packet140_00 := by decide +kernel
def packet140_01 := trio 0x0 0x0 0x0
theorem packet140_01_ok : agrees 16 1 4 0 false true packet140_01 := by decide +kernel
def packet140_10 := trio 0x0 0x0 0x0
theorem packet140_10_ok : agrees 16 1 4 0 true false packet140_10 := by decide +kernel
def packet140_11 := trio 0x0 0x0 0x0
theorem packet140_11_ok : agrees 16 1 4 0 true true packet140_11 := by decide +kernel
def packet140 (i o : Bool) := if i then (if o then packet140_11 else packet140_10) else (if o then packet140_01 else packet140_00)
theorem packet140_ok (i o : Bool) : agrees 16 1 4 0 i o (packet140 i o) := by
  cases i <;> cases o
  · exact packet140_00_ok
  · exact packet140_01_ok
  · exact packet140_10_ok
  · exact packet140_11_ok
def packet141_00 := trio 0x0 0x0 0x0
theorem packet141_00_ok : agrees 16 1 4 1 false false packet141_00 := by decide +kernel
def packet141_01 := trio 0x0 0x0 0x0
theorem packet141_01_ok : agrees 16 1 4 1 false true packet141_01 := by decide +kernel
def packet141_10 := trio 0x0 0x0 0x0
theorem packet141_10_ok : agrees 16 1 4 1 true false packet141_10 := by decide +kernel
def packet141_11 := trio 0x0 0x0 0x0
theorem packet141_11_ok : agrees 16 1 4 1 true true packet141_11 := by decide +kernel
def packet141 (i o : Bool) := if i then (if o then packet141_11 else packet141_10) else (if o then packet141_01 else packet141_00)
theorem packet141_ok (i o : Bool) : agrees 16 1 4 1 i o (packet141 i o) := by
  cases i <;> cases o
  · exact packet141_00_ok
  · exact packet141_01_ok
  · exact packet141_10_ok
  · exact packet141_11_ok
def packet142_00 := trio 0x0 0x0 0x0
theorem packet142_00_ok : agrees 16 1 4 2 false false packet142_00 := by decide +kernel
def packet142_01 := trio 0x0 0x0 0x0
theorem packet142_01_ok : agrees 16 1 4 2 false true packet142_01 := by decide +kernel
def packet142_10 := trio 0x0 0x0 0x0
theorem packet142_10_ok : agrees 16 1 4 2 true false packet142_10 := by decide +kernel
def packet142_11 := trio 0x0 0x0 0x0
theorem packet142_11_ok : agrees 16 1 4 2 true true packet142_11 := by decide +kernel
def packet142 (i o : Bool) := if i then (if o then packet142_11 else packet142_10) else (if o then packet142_01 else packet142_00)
theorem packet142_ok (i o : Bool) : agrees 16 1 4 2 i o (packet142 i o) := by
  cases i <;> cases o
  · exact packet142_00_ok
  · exact packet142_01_ok
  · exact packet142_10_ok
  · exact packet142_11_ok
#print axioms packet142_ok
end Alias29.PairLite

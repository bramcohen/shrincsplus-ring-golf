import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet110_00 := trio 0x0 0x0 0x0
theorem packet110_00_ok : agrees 16 1 1 0 false false packet110_00 := by decide +kernel
def packet110_01 := trio 0x0 0x0 0x0
theorem packet110_01_ok : agrees 16 1 1 0 false true packet110_01 := by decide +kernel
def packet110_10 := trio 0x0 0x0 0x0
theorem packet110_10_ok : agrees 16 1 1 0 true false packet110_10 := by decide +kernel
def packet110_11 := trio 0x0 0x0 0x0
theorem packet110_11_ok : agrees 16 1 1 0 true true packet110_11 := by decide +kernel
def packet110 (i o : Bool) := if i then (if o then packet110_11 else packet110_10) else (if o then packet110_01 else packet110_00)
theorem packet110_ok (i o : Bool) : agrees 16 1 1 0 i o (packet110 i o) := by
  cases i <;> cases o
  · exact packet110_00_ok
  · exact packet110_01_ok
  · exact packet110_10_ok
  · exact packet110_11_ok
def packet111_00 := trio 0x0 0x0 0x0
theorem packet111_00_ok : agrees 16 1 1 1 false false packet111_00 := by decide +kernel
def packet111_01 := trio 0x0 0x0 0x0
theorem packet111_01_ok : agrees 16 1 1 1 false true packet111_01 := by decide +kernel
def packet111_10 := trio 0x0 0x0 0x0
theorem packet111_10_ok : agrees 16 1 1 1 true false packet111_10 := by decide +kernel
def packet111_11 := trio 0x0 0x0 0x0
theorem packet111_11_ok : agrees 16 1 1 1 true true packet111_11 := by decide +kernel
def packet111 (i o : Bool) := if i then (if o then packet111_11 else packet111_10) else (if o then packet111_01 else packet111_00)
theorem packet111_ok (i o : Bool) : agrees 16 1 1 1 i o (packet111 i o) := by
  cases i <;> cases o
  · exact packet111_00_ok
  · exact packet111_01_ok
  · exact packet111_10_ok
  · exact packet111_11_ok
def packet112_00 := trio 0x0 0x0 0x0
theorem packet112_00_ok : agrees 16 1 1 2 false false packet112_00 := by decide +kernel
def packet112_01 := trio 0x0 0x0 0x0
theorem packet112_01_ok : agrees 16 1 1 2 false true packet112_01 := by decide +kernel
def packet112_10 := trio 0x0 0x0 0x0
theorem packet112_10_ok : agrees 16 1 1 2 true false packet112_10 := by decide +kernel
def packet112_11 := trio 0x0 0x0 0x0
theorem packet112_11_ok : agrees 16 1 1 2 true true packet112_11 := by decide +kernel
def packet112 (i o : Bool) := if i then (if o then packet112_11 else packet112_10) else (if o then packet112_01 else packet112_00)
theorem packet112_ok (i o : Bool) : agrees 16 1 1 2 i o (packet112 i o) := by
  cases i <;> cases o
  · exact packet112_00_ok
  · exact packet112_01_ok
  · exact packet112_10_ok
  · exact packet112_11_ok
def packet113_00 := trio 0x0 0x0 0x0
theorem packet113_00_ok : agrees 16 1 1 3 false false packet113_00 := by decide +kernel
def packet113_01 := trio 0x0 0x0 0x0
theorem packet113_01_ok : agrees 16 1 1 3 false true packet113_01 := by decide +kernel
def packet113_10 := trio 0x0 0x0 0x0
theorem packet113_10_ok : agrees 16 1 1 3 true false packet113_10 := by decide +kernel
def packet113_11 := trio 0x0 0x0 0x0
theorem packet113_11_ok : agrees 16 1 1 3 true true packet113_11 := by decide +kernel
def packet113 (i o : Bool) := if i then (if o then packet113_11 else packet113_10) else (if o then packet113_01 else packet113_00)
theorem packet113_ok (i o : Bool) : agrees 16 1 1 3 i o (packet113 i o) := by
  cases i <;> cases o
  · exact packet113_00_ok
  · exact packet113_01_ok
  · exact packet113_10_ok
  · exact packet113_11_ok
def packet114_00 := trio 0x0 0x0 0x0
theorem packet114_00_ok : agrees 16 1 1 4 false false packet114_00 := by decide +kernel
def packet114_01 := trio 0x0 0x0 0x0
theorem packet114_01_ok : agrees 16 1 1 4 false true packet114_01 := by decide +kernel
def packet114_10 := trio 0x0 0x0 0x0
theorem packet114_10_ok : agrees 16 1 1 4 true false packet114_10 := by decide +kernel
def packet114_11 := trio 0x0 0x0 0x0
theorem packet114_11_ok : agrees 16 1 1 4 true true packet114_11 := by decide +kernel
def packet114 (i o : Bool) := if i then (if o then packet114_11 else packet114_10) else (if o then packet114_01 else packet114_00)
theorem packet114_ok (i o : Bool) : agrees 16 1 1 4 i o (packet114 i o) := by
  cases i <;> cases o
  · exact packet114_00_ok
  · exact packet114_01_ok
  · exact packet114_10_ok
  · exact packet114_11_ok
def packet115_00 := trio 0x0 0x0 0x0
theorem packet115_00_ok : agrees 16 1 1 5 false false packet115_00 := by decide +kernel
def packet115_01 := trio 0x0 0x0 0x0
theorem packet115_01_ok : agrees 16 1 1 5 false true packet115_01 := by decide +kernel
def packet115_10 := trio 0x0 0x0 0x0
theorem packet115_10_ok : agrees 16 1 1 5 true false packet115_10 := by decide +kernel
def packet115_11 := trio 0x0 0x0 0x0
theorem packet115_11_ok : agrees 16 1 1 5 true true packet115_11 := by decide +kernel
def packet115 (i o : Bool) := if i then (if o then packet115_11 else packet115_10) else (if o then packet115_01 else packet115_00)
theorem packet115_ok (i o : Bool) : agrees 16 1 1 5 i o (packet115 i o) := by
  cases i <;> cases o
  · exact packet115_00_ok
  · exact packet115_01_ok
  · exact packet115_10_ok
  · exact packet115_11_ok
#print axioms packet115_ok
end Alias29.PairLite

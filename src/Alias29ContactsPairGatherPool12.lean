import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet120_00 := trio 0x0 0x0 0x0
theorem packet120_00_ok : agrees 16 1 2 0 false false packet120_00 := by decide +kernel
def packet120_01 := trio 0x0 0x0 0x0
theorem packet120_01_ok : agrees 16 1 2 0 false true packet120_01 := by decide +kernel
def packet120_10 := trio 0x0 0x0 0x0
theorem packet120_10_ok : agrees 16 1 2 0 true false packet120_10 := by decide +kernel
def packet120_11 := trio 0x0 0x0 0x0
theorem packet120_11_ok : agrees 16 1 2 0 true true packet120_11 := by decide +kernel
def packet120 (i o : Bool) := if i then (if o then packet120_11 else packet120_10) else (if o then packet120_01 else packet120_00)
theorem packet120_ok (i o : Bool) : agrees 16 1 2 0 i o (packet120 i o) := by
  cases i <;> cases o
  · exact packet120_00_ok
  · exact packet120_01_ok
  · exact packet120_10_ok
  · exact packet120_11_ok
def packet121_00 := trio 0x0 0x0 0x0
theorem packet121_00_ok : agrees 16 1 2 1 false false packet121_00 := by decide +kernel
def packet121_01 := trio 0x0 0x0 0x0
theorem packet121_01_ok : agrees 16 1 2 1 false true packet121_01 := by decide +kernel
def packet121_10 := trio 0x0 0x0 0x0
theorem packet121_10_ok : agrees 16 1 2 1 true false packet121_10 := by decide +kernel
def packet121_11 := trio 0x0 0x0 0x0
theorem packet121_11_ok : agrees 16 1 2 1 true true packet121_11 := by decide +kernel
def packet121 (i o : Bool) := if i then (if o then packet121_11 else packet121_10) else (if o then packet121_01 else packet121_00)
theorem packet121_ok (i o : Bool) : agrees 16 1 2 1 i o (packet121 i o) := by
  cases i <;> cases o
  · exact packet121_00_ok
  · exact packet121_01_ok
  · exact packet121_10_ok
  · exact packet121_11_ok
def packet122_00 := trio 0x0 0x0 0x0
theorem packet122_00_ok : agrees 16 1 2 2 false false packet122_00 := by decide +kernel
def packet122_01 := trio 0x0 0x0 0x0
theorem packet122_01_ok : agrees 16 1 2 2 false true packet122_01 := by decide +kernel
def packet122_10 := trio 0x0 0x0 0x0
theorem packet122_10_ok : agrees 16 1 2 2 true false packet122_10 := by decide +kernel
def packet122_11 := trio 0x0 0x0 0x0
theorem packet122_11_ok : agrees 16 1 2 2 true true packet122_11 := by decide +kernel
def packet122 (i o : Bool) := if i then (if o then packet122_11 else packet122_10) else (if o then packet122_01 else packet122_00)
theorem packet122_ok (i o : Bool) : agrees 16 1 2 2 i o (packet122 i o) := by
  cases i <;> cases o
  · exact packet122_00_ok
  · exact packet122_01_ok
  · exact packet122_10_ok
  · exact packet122_11_ok
def packet123_00 := trio 0x0 0x0 0x0
theorem packet123_00_ok : agrees 16 1 2 3 false false packet123_00 := by decide +kernel
def packet123_01 := trio 0x0 0x0 0x0
theorem packet123_01_ok : agrees 16 1 2 3 false true packet123_01 := by decide +kernel
def packet123_10 := trio 0x0 0x0 0x0
theorem packet123_10_ok : agrees 16 1 2 3 true false packet123_10 := by decide +kernel
def packet123_11 := trio 0x0 0x0 0x0
theorem packet123_11_ok : agrees 16 1 2 3 true true packet123_11 := by decide +kernel
def packet123 (i o : Bool) := if i then (if o then packet123_11 else packet123_10) else (if o then packet123_01 else packet123_00)
theorem packet123_ok (i o : Bool) : agrees 16 1 2 3 i o (packet123 i o) := by
  cases i <;> cases o
  · exact packet123_00_ok
  · exact packet123_01_ok
  · exact packet123_10_ok
  · exact packet123_11_ok
def packet124_00 := trio 0x0 0x0 0x0
theorem packet124_00_ok : agrees 16 1 2 4 false false packet124_00 := by decide +kernel
def packet124_01 := trio 0x0 0x0 0x0
theorem packet124_01_ok : agrees 16 1 2 4 false true packet124_01 := by decide +kernel
def packet124_10 := trio 0x0 0x0 0x0
theorem packet124_10_ok : agrees 16 1 2 4 true false packet124_10 := by decide +kernel
def packet124_11 := trio 0x0 0x0 0x0
theorem packet124_11_ok : agrees 16 1 2 4 true true packet124_11 := by decide +kernel
def packet124 (i o : Bool) := if i then (if o then packet124_11 else packet124_10) else (if o then packet124_01 else packet124_00)
theorem packet124_ok (i o : Bool) : agrees 16 1 2 4 i o (packet124 i o) := by
  cases i <;> cases o
  · exact packet124_00_ok
  · exact packet124_01_ok
  · exact packet124_10_ok
  · exact packet124_11_ok
#print axioms packet124_ok
end Alias29.PairLite

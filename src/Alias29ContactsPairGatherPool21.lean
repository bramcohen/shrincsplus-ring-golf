import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet210_00 := trio 0x0 0x0 0x0
theorem packet210_00_ok : agrees 32 1 1 0 false false packet210_00 := by decide +kernel
def packet210_01 := trio 0x0 0x0 0x0
theorem packet210_01_ok : agrees 32 1 1 0 false true packet210_01 := by decide +kernel
def packet210_10 := trio 0x0 0x0 0x0
theorem packet210_10_ok : agrees 32 1 1 0 true false packet210_10 := by decide +kernel
def packet210_11 := trio 0x0 0x0 0x0
theorem packet210_11_ok : agrees 32 1 1 0 true true packet210_11 := by decide +kernel
def packet210 (i o : Bool) := if i then (if o then packet210_11 else packet210_10) else (if o then packet210_01 else packet210_00)
theorem packet210_ok (i o : Bool) : agrees 32 1 1 0 i o (packet210 i o) := by
  cases i <;> cases o
  · exact packet210_00_ok
  · exact packet210_01_ok
  · exact packet210_10_ok
  · exact packet210_11_ok
def packet211_00 := trio 0x0 0x0 0x0
theorem packet211_00_ok : agrees 32 1 1 1 false false packet211_00 := by decide +kernel
def packet211_01 := trio 0x0 0x0 0x0
theorem packet211_01_ok : agrees 32 1 1 1 false true packet211_01 := by decide +kernel
def packet211_10 := trio 0x0 0x0 0x0
theorem packet211_10_ok : agrees 32 1 1 1 true false packet211_10 := by decide +kernel
def packet211_11 := trio 0x0 0x0 0x0
theorem packet211_11_ok : agrees 32 1 1 1 true true packet211_11 := by decide +kernel
def packet211 (i o : Bool) := if i then (if o then packet211_11 else packet211_10) else (if o then packet211_01 else packet211_00)
theorem packet211_ok (i o : Bool) : agrees 32 1 1 1 i o (packet211 i o) := by
  cases i <;> cases o
  · exact packet211_00_ok
  · exact packet211_01_ok
  · exact packet211_10_ok
  · exact packet211_11_ok
def packet212_00 := trio 0x0 0x0 0x0
theorem packet212_00_ok : agrees 32 1 1 2 false false packet212_00 := by decide +kernel
def packet212_01 := trio 0x0 0x0 0x0
theorem packet212_01_ok : agrees 32 1 1 2 false true packet212_01 := by decide +kernel
def packet212_10 := trio 0x0 0x0 0x0
theorem packet212_10_ok : agrees 32 1 1 2 true false packet212_10 := by decide +kernel
def packet212_11 := trio 0x0 0x0 0x0
theorem packet212_11_ok : agrees 32 1 1 2 true true packet212_11 := by decide +kernel
def packet212 (i o : Bool) := if i then (if o then packet212_11 else packet212_10) else (if o then packet212_01 else packet212_00)
theorem packet212_ok (i o : Bool) : agrees 32 1 1 2 i o (packet212 i o) := by
  cases i <;> cases o
  · exact packet212_00_ok
  · exact packet212_01_ok
  · exact packet212_10_ok
  · exact packet212_11_ok
def packet213_00 := trio 0x0 0x0 0x0
theorem packet213_00_ok : agrees 32 1 1 3 false false packet213_00 := by decide +kernel
def packet213_01 := trio 0x0 0x0 0x0
theorem packet213_01_ok : agrees 32 1 1 3 false true packet213_01 := by decide +kernel
def packet213_10 := trio 0x0 0x0 0x0
theorem packet213_10_ok : agrees 32 1 1 3 true false packet213_10 := by decide +kernel
def packet213_11 := trio 0x0 0x0 0x0
theorem packet213_11_ok : agrees 32 1 1 3 true true packet213_11 := by decide +kernel
def packet213 (i o : Bool) := if i then (if o then packet213_11 else packet213_10) else (if o then packet213_01 else packet213_00)
theorem packet213_ok (i o : Bool) : agrees 32 1 1 3 i o (packet213 i o) := by
  cases i <;> cases o
  · exact packet213_00_ok
  · exact packet213_01_ok
  · exact packet213_10_ok
  · exact packet213_11_ok
def packet214_00 := trio 0x0 0x0 0x0
theorem packet214_00_ok : agrees 32 1 1 4 false false packet214_00 := by decide +kernel
def packet214_01 := trio 0x0 0x0 0x0
theorem packet214_01_ok : agrees 32 1 1 4 false true packet214_01 := by decide +kernel
def packet214_10 := trio 0x0 0x0 0x0
theorem packet214_10_ok : agrees 32 1 1 4 true false packet214_10 := by decide +kernel
def packet214_11 := trio 0x0 0x0 0x0
theorem packet214_11_ok : agrees 32 1 1 4 true true packet214_11 := by decide +kernel
def packet214 (i o : Bool) := if i then (if o then packet214_11 else packet214_10) else (if o then packet214_01 else packet214_00)
theorem packet214_ok (i o : Bool) : agrees 32 1 1 4 i o (packet214 i o) := by
  cases i <;> cases o
  · exact packet214_00_ok
  · exact packet214_01_ok
  · exact packet214_10_ok
  · exact packet214_11_ok
def packet215_00 := trio 0x0 0x0 0x0
theorem packet215_00_ok : agrees 32 1 1 5 false false packet215_00 := by decide +kernel
def packet215_01 := trio 0x0 0x0 0x0
theorem packet215_01_ok : agrees 32 1 1 5 false true packet215_01 := by decide +kernel
def packet215_10 := trio 0x0 0x0 0x0
theorem packet215_10_ok : agrees 32 1 1 5 true false packet215_10 := by decide +kernel
def packet215_11 := trio 0x0 0x0 0x0
theorem packet215_11_ok : agrees 32 1 1 5 true true packet215_11 := by decide +kernel
def packet215 (i o : Bool) := if i then (if o then packet215_11 else packet215_10) else (if o then packet215_01 else packet215_00)
theorem packet215_ok (i o : Bool) : agrees 32 1 1 5 i o (packet215 i o) := by
  cases i <;> cases o
  · exact packet215_00_ok
  · exact packet215_01_ok
  · exact packet215_10_ok
  · exact packet215_11_ok
#print axioms packet215_ok
end Alias29.PairLite

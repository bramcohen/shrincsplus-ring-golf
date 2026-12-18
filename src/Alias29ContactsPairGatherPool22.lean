import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet220_00 := trio 0x0 0x0 0x0
theorem packet220_00_ok : agrees 32 1 2 0 false false packet220_00 := by decide +kernel
def packet220_01 := trio 0x0 0x0 0x0
theorem packet220_01_ok : agrees 32 1 2 0 false true packet220_01 := by decide +kernel
def packet220_10 := trio 0x0 0x0 0x0
theorem packet220_10_ok : agrees 32 1 2 0 true false packet220_10 := by decide +kernel
def packet220_11 := trio 0x0 0x0 0x0
theorem packet220_11_ok : agrees 32 1 2 0 true true packet220_11 := by decide +kernel
def packet220 (i o : Bool) := if i then (if o then packet220_11 else packet220_10) else (if o then packet220_01 else packet220_00)
theorem packet220_ok (i o : Bool) : agrees 32 1 2 0 i o (packet220 i o) := by
  cases i <;> cases o
  · exact packet220_00_ok
  · exact packet220_01_ok
  · exact packet220_10_ok
  · exact packet220_11_ok
def packet221_00 := trio 0x0 0x0 0x0
theorem packet221_00_ok : agrees 32 1 2 1 false false packet221_00 := by decide +kernel
def packet221_01 := trio 0x0 0x0 0x0
theorem packet221_01_ok : agrees 32 1 2 1 false true packet221_01 := by decide +kernel
def packet221_10 := trio 0x0 0x0 0x0
theorem packet221_10_ok : agrees 32 1 2 1 true false packet221_10 := by decide +kernel
def packet221_11 := trio 0x0 0x0 0x0
theorem packet221_11_ok : agrees 32 1 2 1 true true packet221_11 := by decide +kernel
def packet221 (i o : Bool) := if i then (if o then packet221_11 else packet221_10) else (if o then packet221_01 else packet221_00)
theorem packet221_ok (i o : Bool) : agrees 32 1 2 1 i o (packet221 i o) := by
  cases i <;> cases o
  · exact packet221_00_ok
  · exact packet221_01_ok
  · exact packet221_10_ok
  · exact packet221_11_ok
def packet222_00 := trio 0x0 0x0 0x0
theorem packet222_00_ok : agrees 32 1 2 2 false false packet222_00 := by decide +kernel
def packet222_01 := trio 0x0 0x0 0x0
theorem packet222_01_ok : agrees 32 1 2 2 false true packet222_01 := by decide +kernel
def packet222_10 := trio 0x0 0x0 0x0
theorem packet222_10_ok : agrees 32 1 2 2 true false packet222_10 := by decide +kernel
def packet222_11 := trio 0x0 0x0 0x0
theorem packet222_11_ok : agrees 32 1 2 2 true true packet222_11 := by decide +kernel
def packet222 (i o : Bool) := if i then (if o then packet222_11 else packet222_10) else (if o then packet222_01 else packet222_00)
theorem packet222_ok (i o : Bool) : agrees 32 1 2 2 i o (packet222 i o) := by
  cases i <;> cases o
  · exact packet222_00_ok
  · exact packet222_01_ok
  · exact packet222_10_ok
  · exact packet222_11_ok
def packet223_00 := trio 0x0 0x0 0x0
theorem packet223_00_ok : agrees 32 1 2 3 false false packet223_00 := by decide +kernel
def packet223_01 := trio 0x0 0x0 0x0
theorem packet223_01_ok : agrees 32 1 2 3 false true packet223_01 := by decide +kernel
def packet223_10 := trio 0x0 0x0 0x0
theorem packet223_10_ok : agrees 32 1 2 3 true false packet223_10 := by decide +kernel
def packet223_11 := trio 0x0 0x0 0x0
theorem packet223_11_ok : agrees 32 1 2 3 true true packet223_11 := by decide +kernel
def packet223 (i o : Bool) := if i then (if o then packet223_11 else packet223_10) else (if o then packet223_01 else packet223_00)
theorem packet223_ok (i o : Bool) : agrees 32 1 2 3 i o (packet223 i o) := by
  cases i <;> cases o
  · exact packet223_00_ok
  · exact packet223_01_ok
  · exact packet223_10_ok
  · exact packet223_11_ok
def packet224_00 := trio 0x0 0x0 0x0
theorem packet224_00_ok : agrees 32 1 2 4 false false packet224_00 := by decide +kernel
def packet224_01 := trio 0x0 0x0 0x0
theorem packet224_01_ok : agrees 32 1 2 4 false true packet224_01 := by decide +kernel
def packet224_10 := trio 0x0 0x0 0x0
theorem packet224_10_ok : agrees 32 1 2 4 true false packet224_10 := by decide +kernel
def packet224_11 := trio 0x0 0x0 0x0
theorem packet224_11_ok : agrees 32 1 2 4 true true packet224_11 := by decide +kernel
def packet224 (i o : Bool) := if i then (if o then packet224_11 else packet224_10) else (if o then packet224_01 else packet224_00)
theorem packet224_ok (i o : Bool) : agrees 32 1 2 4 i o (packet224 i o) := by
  cases i <;> cases o
  · exact packet224_00_ok
  · exact packet224_01_ok
  · exact packet224_10_ok
  · exact packet224_11_ok
#print axioms packet224_ok
end Alias29.PairLite

import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet010_00 := trio 0x0 0x0 0x0
theorem packet010_00_ok : agrees 16 0 1 0 false false packet010_00 := by decide +kernel
def packet010_01 := trio 0x0 0x0 0x0
theorem packet010_01_ok : agrees 16 0 1 0 false true packet010_01 := by decide +kernel
def packet010_10 := trio 0x0 0x0 0x0
theorem packet010_10_ok : agrees 16 0 1 0 true false packet010_10 := by decide +kernel
def packet010_11 := trio 0x0 0x0 0x0
theorem packet010_11_ok : agrees 16 0 1 0 true true packet010_11 := by decide +kernel
def packet010 (i o : Bool) := if i then (if o then packet010_11 else packet010_10) else (if o then packet010_01 else packet010_00)
theorem packet010_ok (i o : Bool) : agrees 16 0 1 0 i o (packet010 i o) := by
  cases i <;> cases o
  · exact packet010_00_ok
  · exact packet010_01_ok
  · exact packet010_10_ok
  · exact packet010_11_ok
def packet011_00 := trio 0x0 0x0 0x0
theorem packet011_00_ok : agrees 16 0 1 1 false false packet011_00 := by decide +kernel
def packet011_01 := trio 0x0 0x0 0x0
theorem packet011_01_ok : agrees 16 0 1 1 false true packet011_01 := by decide +kernel
def packet011_10 := trio 0x0 0x0 0x0
theorem packet011_10_ok : agrees 16 0 1 1 true false packet011_10 := by decide +kernel
def packet011_11 := trio 0x0 0x0 0x0
theorem packet011_11_ok : agrees 16 0 1 1 true true packet011_11 := by decide +kernel
def packet011 (i o : Bool) := if i then (if o then packet011_11 else packet011_10) else (if o then packet011_01 else packet011_00)
theorem packet011_ok (i o : Bool) : agrees 16 0 1 1 i o (packet011 i o) := by
  cases i <;> cases o
  · exact packet011_00_ok
  · exact packet011_01_ok
  · exact packet011_10_ok
  · exact packet011_11_ok
def packet012_00 := trio 0x0 0x0 0x0
theorem packet012_00_ok : agrees 16 0 1 2 false false packet012_00 := by decide +kernel
def packet012_01 := trio 0x0 0x0 0x0
theorem packet012_01_ok : agrees 16 0 1 2 false true packet012_01 := by decide +kernel
def packet012_10 := trio 0x0 0x0 0x0
theorem packet012_10_ok : agrees 16 0 1 2 true false packet012_10 := by decide +kernel
def packet012_11 := trio 0x0 0x0 0x0
theorem packet012_11_ok : agrees 16 0 1 2 true true packet012_11 := by decide +kernel
def packet012 (i o : Bool) := if i then (if o then packet012_11 else packet012_10) else (if o then packet012_01 else packet012_00)
theorem packet012_ok (i o : Bool) : agrees 16 0 1 2 i o (packet012 i o) := by
  cases i <;> cases o
  · exact packet012_00_ok
  · exact packet012_01_ok
  · exact packet012_10_ok
  · exact packet012_11_ok
def packet013_00 := trio 0x0 0x0 0x0
theorem packet013_00_ok : agrees 16 0 1 3 false false packet013_00 := by decide +kernel
def packet013_01 := trio 0x0 0x0 0x0
theorem packet013_01_ok : agrees 16 0 1 3 false true packet013_01 := by decide +kernel
def packet013_10 := trio 0x0 0x0 0x0
theorem packet013_10_ok : agrees 16 0 1 3 true false packet013_10 := by decide +kernel
def packet013_11 := trio 0x0 0x0 0x0
theorem packet013_11_ok : agrees 16 0 1 3 true true packet013_11 := by decide +kernel
def packet013 (i o : Bool) := if i then (if o then packet013_11 else packet013_10) else (if o then packet013_01 else packet013_00)
theorem packet013_ok (i o : Bool) : agrees 16 0 1 3 i o (packet013 i o) := by
  cases i <;> cases o
  · exact packet013_00_ok
  · exact packet013_01_ok
  · exact packet013_10_ok
  · exact packet013_11_ok
def packet014_00 := trio 0x0 0x0 0x0
theorem packet014_00_ok : agrees 16 0 1 4 false false packet014_00 := by decide +kernel
def packet014_01 := trio 0x0 0x0 0x0
theorem packet014_01_ok : agrees 16 0 1 4 false true packet014_01 := by decide +kernel
def packet014_10 := trio 0x0 0x0 0x0
theorem packet014_10_ok : agrees 16 0 1 4 true false packet014_10 := by decide +kernel
def packet014_11 := trio 0x0 0x0 0x0
theorem packet014_11_ok : agrees 16 0 1 4 true true packet014_11 := by decide +kernel
def packet014 (i o : Bool) := if i then (if o then packet014_11 else packet014_10) else (if o then packet014_01 else packet014_00)
theorem packet014_ok (i o : Bool) : agrees 16 0 1 4 i o (packet014 i o) := by
  cases i <;> cases o
  · exact packet014_00_ok
  · exact packet014_01_ok
  · exact packet014_10_ok
  · exact packet014_11_ok
def packet015_00 := trio 0x0 0x0 0x0
theorem packet015_00_ok : agrees 16 0 1 5 false false packet015_00 := by decide +kernel
def packet015_01 := trio 0x0 0x0 0x0
theorem packet015_01_ok : agrees 16 0 1 5 false true packet015_01 := by decide +kernel
def packet015_10 := trio 0x0 0x0 0x0
theorem packet015_10_ok : agrees 16 0 1 5 true false packet015_10 := by decide +kernel
def packet015_11 := trio 0x0 0x0 0x0
theorem packet015_11_ok : agrees 16 0 1 5 true true packet015_11 := by decide +kernel
def packet015 (i o : Bool) := if i then (if o then packet015_11 else packet015_10) else (if o then packet015_01 else packet015_00)
theorem packet015_ok (i o : Bool) : agrees 16 0 1 5 i o (packet015 i o) := by
  cases i <;> cases o
  · exact packet015_00_ok
  · exact packet015_01_ok
  · exact packet015_10_ok
  · exact packet015_11_ok
#print axioms packet015_ok
end Alias29.PairLite

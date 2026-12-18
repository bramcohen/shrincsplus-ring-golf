import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet020_00 := trio 0x0 0x0 0x0
theorem packet020_00_ok : agrees 16 0 2 0 false false packet020_00 := by decide +kernel
def packet020_01 := trio 0x0 0x0 0x0
theorem packet020_01_ok : agrees 16 0 2 0 false true packet020_01 := by decide +kernel
def packet020_10 := trio 0x0 0x0 0x0
theorem packet020_10_ok : agrees 16 0 2 0 true false packet020_10 := by decide +kernel
def packet020_11 := trio 0x0 0x0 0x0
theorem packet020_11_ok : agrees 16 0 2 0 true true packet020_11 := by decide +kernel
def packet020 (i o : Bool) := if i then (if o then packet020_11 else packet020_10) else (if o then packet020_01 else packet020_00)
theorem packet020_ok (i o : Bool) : agrees 16 0 2 0 i o (packet020 i o) := by
  cases i <;> cases o
  · exact packet020_00_ok
  · exact packet020_01_ok
  · exact packet020_10_ok
  · exact packet020_11_ok
def packet021_00 := trio 0x0 0x0 0x0
theorem packet021_00_ok : agrees 16 0 2 1 false false packet021_00 := by decide +kernel
def packet021_01 := trio 0x0 0x0 0x0
theorem packet021_01_ok : agrees 16 0 2 1 false true packet021_01 := by decide +kernel
def packet021_10 := trio 0x0 0x0 0x0
theorem packet021_10_ok : agrees 16 0 2 1 true false packet021_10 := by decide +kernel
def packet021_11 := trio 0x0 0x0 0x0
theorem packet021_11_ok : agrees 16 0 2 1 true true packet021_11 := by decide +kernel
def packet021 (i o : Bool) := if i then (if o then packet021_11 else packet021_10) else (if o then packet021_01 else packet021_00)
theorem packet021_ok (i o : Bool) : agrees 16 0 2 1 i o (packet021 i o) := by
  cases i <;> cases o
  · exact packet021_00_ok
  · exact packet021_01_ok
  · exact packet021_10_ok
  · exact packet021_11_ok
def packet022_00 := trio 0x0 0x0 0x0
theorem packet022_00_ok : agrees 16 0 2 2 false false packet022_00 := by decide +kernel
def packet022_01 := trio 0x0 0x0 0x0
theorem packet022_01_ok : agrees 16 0 2 2 false true packet022_01 := by decide +kernel
def packet022_10 := trio 0x0 0x0 0x0
theorem packet022_10_ok : agrees 16 0 2 2 true false packet022_10 := by decide +kernel
def packet022_11 := trio 0x0 0x0 0x0
theorem packet022_11_ok : agrees 16 0 2 2 true true packet022_11 := by decide +kernel
def packet022 (i o : Bool) := if i then (if o then packet022_11 else packet022_10) else (if o then packet022_01 else packet022_00)
theorem packet022_ok (i o : Bool) : agrees 16 0 2 2 i o (packet022 i o) := by
  cases i <;> cases o
  · exact packet022_00_ok
  · exact packet022_01_ok
  · exact packet022_10_ok
  · exact packet022_11_ok
def packet023_00 := trio 0x0 0x0 0x0
theorem packet023_00_ok : agrees 16 0 2 3 false false packet023_00 := by decide +kernel
def packet023_01 := trio 0x0 0x0 0x0
theorem packet023_01_ok : agrees 16 0 2 3 false true packet023_01 := by decide +kernel
def packet023_10 := trio 0x0 0x0 0x0
theorem packet023_10_ok : agrees 16 0 2 3 true false packet023_10 := by decide +kernel
def packet023_11 := trio 0x0 0x0 0x0
theorem packet023_11_ok : agrees 16 0 2 3 true true packet023_11 := by decide +kernel
def packet023 (i o : Bool) := if i then (if o then packet023_11 else packet023_10) else (if o then packet023_01 else packet023_00)
theorem packet023_ok (i o : Bool) : agrees 16 0 2 3 i o (packet023 i o) := by
  cases i <;> cases o
  · exact packet023_00_ok
  · exact packet023_01_ok
  · exact packet023_10_ok
  · exact packet023_11_ok
def packet024_00 := trio 0x0 0x0 0x0
theorem packet024_00_ok : agrees 16 0 2 4 false false packet024_00 := by decide +kernel
def packet024_01 := trio 0x0 0x0 0x0
theorem packet024_01_ok : agrees 16 0 2 4 false true packet024_01 := by decide +kernel
def packet024_10 := trio 0x0 0x0 0x0
theorem packet024_10_ok : agrees 16 0 2 4 true false packet024_10 := by decide +kernel
def packet024_11 := trio 0x0 0x0 0x0
theorem packet024_11_ok : agrees 16 0 2 4 true true packet024_11 := by decide +kernel
def packet024 (i o : Bool) := if i then (if o then packet024_11 else packet024_10) else (if o then packet024_01 else packet024_00)
theorem packet024_ok (i o : Bool) : agrees 16 0 2 4 i o (packet024 i o) := by
  cases i <;> cases o
  · exact packet024_00_ok
  · exact packet024_01_ok
  · exact packet024_10_ok
  · exact packet024_11_ok
#print axioms packet024_ok
end Alias29.PairLite

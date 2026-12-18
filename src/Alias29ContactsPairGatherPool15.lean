import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet150_00 := trio 0x0 0x0 0x0
theorem packet150_00_ok : agrees 16 1 5 0 false false packet150_00 := by decide +kernel
def packet150_01 := trio 0x0 0x0 0x0
theorem packet150_01_ok : agrees 16 1 5 0 false true packet150_01 := by decide +kernel
def packet150_10 := trio 0x0 0x0 0x0
theorem packet150_10_ok : agrees 16 1 5 0 true false packet150_10 := by decide +kernel
def packet150_11 := trio 0x0 0x0 0x0
theorem packet150_11_ok : agrees 16 1 5 0 true true packet150_11 := by decide +kernel
def packet150 (i o : Bool) := if i then (if o then packet150_11 else packet150_10) else (if o then packet150_01 else packet150_00)
theorem packet150_ok (i o : Bool) : agrees 16 1 5 0 i o (packet150 i o) := by
  cases i <;> cases o
  · exact packet150_00_ok
  · exact packet150_01_ok
  · exact packet150_10_ok
  · exact packet150_11_ok
def packet151_00 := trio 0x0 0x0 0x0
theorem packet151_00_ok : agrees 16 1 5 1 false false packet151_00 := by decide +kernel
def packet151_01 := trio 0x0 0x0 0x0
theorem packet151_01_ok : agrees 16 1 5 1 false true packet151_01 := by decide +kernel
def packet151_10 := trio 0x0 0x0 0x0
theorem packet151_10_ok : agrees 16 1 5 1 true false packet151_10 := by decide +kernel
def packet151_11 := trio 0x0 0x0 0x0
theorem packet151_11_ok : agrees 16 1 5 1 true true packet151_11 := by decide +kernel
def packet151 (i o : Bool) := if i then (if o then packet151_11 else packet151_10) else (if o then packet151_01 else packet151_00)
theorem packet151_ok (i o : Bool) : agrees 16 1 5 1 i o (packet151 i o) := by
  cases i <;> cases o
  · exact packet151_00_ok
  · exact packet151_01_ok
  · exact packet151_10_ok
  · exact packet151_11_ok
#print axioms packet151_ok
end Alias29.PairLite

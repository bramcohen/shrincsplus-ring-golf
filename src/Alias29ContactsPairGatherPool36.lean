import Alias29ContactsPairGatherCell
namespace Alias29.PairLite
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 400000
def packet360_00 := trio 0x0 0x0 0x4e0ec50e2e8fd43d00000000000000000000000b52e9f1e7d20d827c0000000000000000000000a84042a1cd3242ce220000000000000000000004402be8c6d0f67420840000000000000000000005b784f8007c6e23cbeb000000
theorem packet360_00_ok : agrees 64 1 6 0 false false packet360_00 := by decide +kernel
def packet360_01 := trio 0x0 0x0 0x123f9f2a6fddb8de000000000000000000000002fcd7027a02653d080000000000000000000000397853da437cc5d9c000000000000000000000024b22332592f0b320e00000000000000000000009d57396b9423194e470000000
theorem packet360_01_ok : agrees 64 1 6 0 false true packet360_01 := by decide +kernel
def packet360_10 := trio 0x0 0x0 0x0
theorem packet360_10_ok : agrees 64 1 6 0 true false packet360_10 := by decide +kernel
def packet360_11 := trio 0x0 0x0 0x0
theorem packet360_11_ok : agrees 64 1 6 0 true true packet360_11 := by decide +kernel
def packet360 (i o : Bool) := if i then (if o then packet360_11 else packet360_10) else (if o then packet360_01 else packet360_00)
theorem packet360_ok (i o : Bool) : agrees 64 1 6 0 i o (packet360 i o) := by
  cases i <;> cases o
  · exact packet360_00_ok
  · exact packet360_01_ok
  · exact packet360_10_ok
  · exact packet360_11_ok
#print axioms packet360_ok
end Alias29.PairLite

import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval3305 : markValue 1 1 3 3 2 0 base = (0x0:Int) ∧
  markValue 1 1 3 3 2 1 base = (0x8612089da96f5e5e9a000:Int) ∧
  markValue 1 1 3 3 3 0 base = (0x0:Int) ∧
  markValue 1 1 3 4 0 1 base = (0x7d2ba3aae7f6a0700:Int) ∧
  markValue 1 1 3 4 0 2 base = (0xf95cf00e7a1d539f200000000000000006f6988baba4dc7683f000:Int) ∧
  markValue 1 1 3 4 1 0 base = (0x0:Int) ∧
  markValue 1 1 3 4 1 1 base = (0x2184f524912b75abe9800:Int) ∧
  markValue 1 1 3 4 2 0 base = (0x0:Int) := by decide +kernel
#print axioms meval3305
end Alias29.FastRows

import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval4305 : markValue 2 0 3 3 2 0 base = (0x0:Int) ∧
  markValue 2 0 3 3 2 1 base = (0x598b64214cdcf4569176a39000:Int) ∧
  markValue 2 0 3 3 3 0 base = (0x0:Int) ∧
  markValue 2 0 3 4 0 1 base = (0x3dc8620383e60d10cb100:Int) ∧
  markValue 2 0 3 4 0 2 base = (0x2b978227baf030f7f9462a000000000001375dd47dcb13a20b035abd000:Int) ∧
  markValue 2 0 3 4 1 0 base = (0x0:Int) ∧
  markValue 2 0 3 4 1 1 base = (0xb9002a8df64b9cdfa25803800:Int) ∧
  markValue 2 0 3 4 2 0 base = (0x0:Int) := by decide +kernel
#print axioms meval4305
end Alias29.FastRows

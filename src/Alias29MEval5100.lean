import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval5100 : markValue 8 0 1 1 0 1 base = (0x0:Int) ∧
  markValue 8 0 1 1 0 2 base = (0x0:Int) ∧
  markValue 8 0 1 1 0 3 base = (0x0:Int) ∧
  markValue 8 0 1 1 0 4 base = (0x0:Int) ∧
  markValue 8 0 1 1 0 5 base = (0x0:Int) ∧
  markValue 8 0 1 1 1 0 base = (0x0:Int) ∧
  markValue 8 0 1 1 1 1 base = (0x0:Int) ∧
  markValue 8 0 1 1 1 2 base = (0x885363a8cc9e8e0000000000000000000544c8d1e3dcc2458000:Int) := by decide +kernel
#print axioms meval5100
end Alias29.FastRows

import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval1201 : markValue 1 3 2 2 0 4 base = (0x0:Int) ∧
  markValue 1 3 2 3 0 1 base = (0x0:Int) ∧
  markValue 1 3 2 3 0 2 base = (0x0:Int) ∧
  markValue 1 3 2 3 0 3 base = (0x0:Int) ∧
  markValue 1 3 2 4 0 1 base = (0x0:Int) ∧
  markValue 1 3 2 4 0 2 base = (0x0:Int) ∧
  markValue 1 3 2 5 0 1 base = (0x0:Int) := by decide +kernel
#print axioms meval1201
end Alias29.FastRows

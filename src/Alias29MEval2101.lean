import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval2101 : markValue 1 2 1 2 0 4 base = (0x0:Int) ∧
  markValue 1 2 1 3 0 1 base = (0x0:Int) ∧
  markValue 1 2 1 3 0 2 base = (0x0:Int) ∧
  markValue 1 2 1 3 0 3 base = (0x0:Int) ∧
  markValue 1 2 1 4 0 1 base = (0x0:Int) ∧
  markValue 1 2 1 4 0 2 base = (0x0:Int) ∧
  markValue 1 2 1 5 0 1 base = (0x0:Int) := by decide +kernel
#print axioms meval2101
end Alias29.FastRows

-- probe untimed40 1231

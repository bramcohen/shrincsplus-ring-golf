import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval3306 : markValue 1 1 3 5 0 1 base = (0x86ecd34028d8cf9f6a00:Int) ∧
  markValue 1 1 3 5 1 0 base = (0x0:Int) := by decide +kernel
#print axioms meval3306
end Alias29.FastRows

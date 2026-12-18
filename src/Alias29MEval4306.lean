import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval4306 : markValue 2 0 3 5 0 1 base = (0x17a5c370f5b08f76f383f6200:Int) ∧
  markValue 2 0 3 5 1 0 base = (0x0:Int) := by decide +kernel
#print axioms meval4306
end Alias29.FastRows

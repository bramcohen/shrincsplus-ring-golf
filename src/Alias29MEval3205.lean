import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval3205 : markValue 1 1 2 3 2 0 base = (0x0:Int) ∧
  markValue 1 1 2 3 2 1 base = (0x0:Int) ∧
  markValue 1 1 2 3 3 0 base = (0x0:Int) ∧
  markValue 1 1 2 4 0 1 base = (0x0:Int) ∧
  markValue 1 1 2 4 0 2 base = (0x4b8c283bb7a43a72000000000000000002c8561106d294ed830000:Int) ∧
  markValue 1 1 2 4 1 0 base = (0x0:Int) ∧
  markValue 1 1 2 4 1 1 base = (0x0:Int) ∧
  markValue 1 1 2 4 2 0 base = (0x0:Int) := by decide +kernel
#print axioms meval3205
end Alias29.FastRows

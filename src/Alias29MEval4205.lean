import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval4205 : markValue 2 0 2 3 2 0 base = (0x0:Int) ∧
  markValue 2 0 2 3 2 1 base = (0x0:Int) ∧
  markValue 2 0 2 3 3 0 base = (0x0:Int) ∧
  markValue 2 0 2 4 0 1 base = (0x0:Int) ∧
  markValue 2 0 2 4 0 2 base = (0xcdd0ee1ffd49b79cc98900000000000007b8220a25a0ffc8409f140000:Int) ∧
  markValue 2 0 2 4 1 0 base = (0x0:Int) ∧
  markValue 2 0 2 4 1 1 base = (0x0:Int) ∧
  markValue 2 0 2 4 2 0 base = (0x0:Int) := by decide +kernel
#print axioms meval4205
end Alias29.FastRows

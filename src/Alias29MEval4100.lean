import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval4100 : markValue 2 0 1 1 0 1 base = (0x0:Int) ∧
  markValue 2 0 1 1 0 2 base = (0x0:Int) ∧
  markValue 2 0 1 1 0 3 base = (0x0:Int) ∧
  markValue 2 0 1 1 0 4 base = (0x0:Int) ∧
  markValue 2 0 1 1 0 5 base = (0x0:Int) ∧
  markValue 2 0 1 1 1 0 base = (0x0:Int) ∧
  markValue 2 0 1 1 1 1 base = (0x0:Int) ∧
  markValue 2 0 1 1 1 2 base = (0x18e13e41070c1e00000000000000000000f77c74e855fa088000:Int) := by decide +kernel
#print axioms meval4100
end Alias29.FastRows

-- Paired timing sample of twenty modules.

import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval4204 : markValue 2 0 2 2 3 1 base = (0x0:Int) ∧
  markValue 2 0 2 2 4 0 base = (0x0:Int) ∧
  markValue 2 0 2 3 0 1 base = (0x0:Int) ∧
  markValue 2 0 2 3 0 2 base = (0x2a25d558e726644adc0000000000000001952f09c8696ba9ad98000:Int) ∧
  markValue 2 0 2 3 0 3 base = (0x3b01d82081ba7054d3afd0000000000002f1f2f8ffbfc29bd66cdc60000000000006b92c91203bdb936cc6f4e0000:Int) ∧
  markValue 2 0 2 3 1 0 base = (0x0:Int) ∧
  markValue 2 0 2 3 1 1 base = (0x0:Int) ∧
  markValue 2 0 2 3 1 2 base = (0x7085b86dda3a01668a5fa00000000000043d8290cd689bd222757b80000:Int) := by decide +kernel
#print axioms meval4204
end Alias29.FastRows

-- Paired timing sample of twenty modules.

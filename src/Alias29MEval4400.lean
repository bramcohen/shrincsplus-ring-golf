import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval4400 : markValue 2 0 4 0 1 0 base = (0x0:Int) ∧
  markValue 2 0 4 0 1 1 base = (0x0:Int) ∧
  markValue 2 0 4 0 1 2 base = (0x0:Int) ∧
  markValue 2 0 4 0 1 3 base = (0x0:Int) ∧
  markValue 2 0 4 0 1 4 base = (0x0:Int) ∧
  markValue 2 0 4 0 1 5 base = (0x0:Int) ∧
  markValue 2 0 4 0 2 0 base = (0x59633e84000000000000000000000000015ea44ca40:Int) ∧
  markValue 2 0 4 0 2 1 base = (0x3bff48f4dd0000000000000000000000035d7c097741800000000000000000000009bbc7d06ba6600:Int) := by decide +kernel
#print axioms meval4400
end Alias29.FastRows

import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval5400 : markValue 8 0 4 0 1 0 base = (0x0:Int) ∧
  markValue 8 0 4 0 1 1 base = (0x0:Int) ∧
  markValue 8 0 4 0 1 2 base = (0x0:Int) ∧
  markValue 8 0 4 0 1 3 base = (0x0:Int) ∧
  markValue 8 0 4 0 1 4 base = (0x0:Int) ∧
  markValue 8 0 4 0 1 5 base = (0x0:Int) ∧
  markValue 8 0 4 0 2 0 base = (0x101dbdcd000000000000000000000000003d4ccee600:Int) ∧
  markValue 8 0 4 0 2 1 base = (0xf4f432999d80000000000000000000000d5e6ddce53e00000000000000000000002617f80fe6c2000:Int) := by decide +kernel
#print axioms meval5400
end Alias29.FastRows

import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval4203 : markValue 2 0 2 2 1 0 base = (0x0:Int) ∧
  markValue 2 0 2 2 1 1 base = (0x0:Int) ∧
  markValue 2 0 2 2 1 2 base = (0x16c44c39e73017d4fb8000000000000000dd08c42e6c4775b5cb0000:Int) ∧
  markValue 2 0 2 2 1 3 base = (0x1fe84d9b82085dd0acd41a0000000000019b3239bee14c7e56f2c5bc000000000003aeb057883255d5e06c8f2c0000:Int) ∧
  markValue 2 0 2 2 2 0 base = (0x0:Int) ∧
  markValue 2 0 2 2 2 1 base = (0x0:Int) ∧
  markValue 2 0 2 2 2 2 base = (0x3c53b55e459c878234795400000000000249239f6f7467bf665590e00000:Int) ∧
  markValue 2 0 2 2 3 0 base = (0x0:Int) := by decide +kernel
#print axioms meval4203
end Alias29.FastRows

import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval3203 : markValue 1 1 2 2 1 0 base = (0x0:Int) ∧
  markValue 1 1 2 2 1 1 base = (0x0:Int) ∧
  markValue 1 1 2 2 1 2 base = (0x1995464a722c2200000000000000000000f56e008d284e970000:Int) ∧
  markValue 1 1 2 2 1 3 base = (0x64f23389256a2e2e00000000000000000507d325bc752b3be180000000000000000b74b61cf7c50135f8c0000:Int) ∧
  markValue 1 1 2 2 2 0 base = (0x0:Int) ∧
  markValue 1 1 2 2 2 1 base = (0x0:Int) ∧
  markValue 1 1 2 2 2 2 base = (0x541a0ada2feb0f8200000000000000000321e4144e5abb7b0300000:Int) ∧
  markValue 1 1 2 2 3 0 base = (0x0:Int) := by decide +kernel
#print axioms meval3203
end Alias29.FastRows

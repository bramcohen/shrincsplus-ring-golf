import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval5305 : markValue 8 0 3 3 2 0 base = (0x0:Int) ∧
  markValue 8 0 3 3 2 1 base = (0x3baeaad011a8b62993974143800:Int) ∧
  markValue 8 0 3 3 3 0 base = (0x0:Int) ∧
  markValue 8 0 3 4 0 1 base = (0x1d5ea0442eea0cd926e400:Int) ∧
  markValue 8 0 3 4 0 2 base = (0x1d0a30376ae32bf4369430800000000000cf871ca50b9ae90192a2068000:Int) ∧
  markValue 8 0 3 4 1 0 base = (0x0:Int) ∧
  markValue 8 0 3 4 1 1 base = (0x7b35abad5112e5de091b801c00:Int) ∧
  markValue 8 0 3 4 2 0 base = (0x0:Int) := by decide +kernel
#print axioms meval5305
end Alias29.FastRows

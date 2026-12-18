import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval3204 : markValue 1 1 2 2 3 1 base = (0x0:Int) ∧
  markValue 1 1 2 2 4 0 base = (0x0:Int) ∧
  markValue 1 1 2 3 0 1 base = (0x0:Int) ∧
  markValue 1 1 2 3 0 2 base = (0x57b699f47f43a0000000000000000000033c00f71b7858dc000:Int) ∧
  markValue 1 1 2 3 0 3 base = (0x1597b7a5cffd31a9e000000000000000010f9e03c9adf86cc6200000000000000002663116a39c73c04830000:Int) ∧
  markValue 1 1 2 3 1 0 base = (0x0:Int) ∧
  markValue 1 1 2 3 1 1 base = (0x0:Int) ∧
  markValue 1 1 2 3 1 2 base = (0x14ff55ca461c8eda000000000000000000c7beab287ac7d1d0c0000:Int) := by decide +kernel
#print axioms meval3204
end Alias29.FastRows

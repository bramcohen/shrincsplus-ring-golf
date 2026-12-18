import Alias29MarkRows
namespace Alias29.FastRows
set_option maxHeartbeats 90000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1300000
theorem meval3304 : markValue 1 1 3 2 3 1 base = (0x202d902f6026ee7d1b8000:Int) ∧
  markValue 1 1 3 2 4 0 base = (0x0:Int) ∧
  markValue 1 1 3 3 0 1 base = (0x679bb52f3a6280:Int) ∧
  markValue 1 1 3 3 0 2 base = (0xce6832f416503b0000000000000000000685d772f9be1d42800:Int) ∧
  markValue 1 1 3 3 0 3 base = (0x13466b021b356e0278000000000000000137df4d2944d1d6fb8800000000000000039f6254e405aeef1e38000:Int) ∧
  markValue 1 1 3 3 1 0 base = (0x0:Int) ∧
  markValue 1 1 3 3 1 1 base = (0x1e4b25060d93c49400:Int) ∧
  markValue 1 1 3 3 1 2 base = (0x3c59b3c20f0c619ed80000000000000001c540ef901f0e2abc74000:Int) := by decide +kernel
#print axioms meval3304
end Alias29.FastRows

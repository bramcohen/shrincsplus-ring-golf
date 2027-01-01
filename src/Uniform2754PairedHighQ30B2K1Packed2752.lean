import Uniform2754PairedHighQ30B2DataPacked2752
import Uniform2754PairedHighQ30B3DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B2
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail1f0 : checkCheap 16 2 Q30B3.output tails 1 0 8 22 13 = true := by decide +kernel
theorem tail1f1 : checkCheap 16 2 Q30B3.output tails 1 1 8 22 13 = true := by decide +kernel
theorem tail1f2 : checkCheap 16 2 Q30B3.output tails 1 2 8 22 13 = true := by decide +kernel
theorem local1 : checkLocal 16 2 30 8 Q30B3.output output tails 1 = true := by decide +kernel
#print axioms tail1f0
#print axioms tail1f1
#print axioms tail1f2
#print axioms local1
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B2

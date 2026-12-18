import Uniform2754PairedHighQ34B1U64Data
import Uniform2754PairedHighQ34B2Data
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U64
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail1f0 : checkCheap 64 1 Q34B2.output tails 1 0 8 26 13 = true := by decide +kernel
theorem tail1f1 : checkCheap 64 1 Q34B2.output tails 1 1 8 26 13 = true := by decide +kernel
theorem tail1f2 : checkCheap 64 1 Q34B2.output tails 1 2 8 26 13 = true := by decide +kernel
theorem local1 : checkLocal 64 1 34 8 Q34B2.output output tails 1 = true := by decide +kernel
#print axioms local1
#print axioms tail1f2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U64

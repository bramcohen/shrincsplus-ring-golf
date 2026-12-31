import Uniform2754PairedHighQ34B1U64DataPacked2752
import Uniform2754PairedHighQ34B2DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U64
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail5f0 : checkCheap 64 1 Q34B2.output tails 5 0 8 22 13 = true := by decide +kernel
theorem tail5f1 : checkCheap 64 1 Q34B2.output tails 5 1 8 22 13 = true := by decide +kernel
theorem tail5f2 : checkCheap 64 1 Q34B2.output tails 5 2 8 22 13 = true := by decide +kernel
theorem local5 : checkLocal 64 1 34 8 Q34B2.output output tails 5 = true := by decide +kernel
#print axioms tail5f0
#print axioms tail5f1
#print axioms tail5f2
#print axioms local5
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U64

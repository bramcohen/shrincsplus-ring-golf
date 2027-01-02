import Uniform2754PairedHighQ34B1U64DataPacked2752
import Uniform2754PairedHighQ34B2DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U64
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail3f0 : checkCheap 64 1 Q34B2.output tails 3 0 8 24 13 = true := by decide +kernel
theorem tail3f1 : checkCheap 64 1 Q34B2.output tails 3 1 8 24 13 = true := by decide +kernel
theorem tail3f2 : checkCheap 64 1 Q34B2.output tails 3 2 8 24 13 = true := by decide +kernel
theorem local3 : checkLocal 64 1 34 8 Q34B2.output output tails 3 = true := by decide +kernel
#print axioms tail3f0
#print axioms tail3f1
#print axioms tail3f2
#print axioms local3
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U64

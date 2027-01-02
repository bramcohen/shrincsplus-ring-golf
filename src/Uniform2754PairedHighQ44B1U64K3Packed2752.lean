import Uniform2754PairedHighQ44B1U64DataPacked2752
import Uniform2754PairedHighQ44B2DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U64
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail3f0 : checkCheap 64 1 Q44B2.output tails 3 0 10 32 13 = true := by decide +kernel
theorem tail3f1 : checkCheap 64 1 Q44B2.output tails 3 1 10 32 13 = true := by decide +kernel
theorem tail3f2 : checkCheap 64 1 Q44B2.output tails 3 2 10 32 13 = true := by decide +kernel
theorem local3 : checkLocal 64 1 44 10 Q44B2.output output tails 3 = true := by decide +kernel
#print axioms tail3f0
#print axioms tail3f1
#print axioms tail3f2
#print axioms local3
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U64

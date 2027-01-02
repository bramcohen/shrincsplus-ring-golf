import Uniform2754PairedHighQ44B1U64DataPacked2752
import Uniform2754PairedHighQ44B2DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U64
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail0f0 : checkCheap 64 1 Q44B2.output tails 0 0 10 35 13 = true := by decide +kernel
theorem tail0f1 : checkCheap 64 1 Q44B2.output tails 0 1 10 35 13 = true := by decide +kernel
theorem tail0f2 : checkCheap 64 1 Q44B2.output tails 0 2 10 35 13 = true := by decide +kernel
theorem local0 : checkLocal 64 1 44 10 Q44B2.output output tails 0 = true := by decide +kernel
#print axioms tail0f0
#print axioms tail0f1
#print axioms tail0f2
#print axioms local0
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U64

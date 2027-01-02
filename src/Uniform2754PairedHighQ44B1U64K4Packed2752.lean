import Uniform2754PairedHighQ44B1U64DataPacked2752
import Uniform2754PairedHighQ44B2DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U64
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail4f0 : checkCheap 64 1 Q44B2.output tails 4 0 10 31 13 = true := by decide +kernel
theorem tail4f1 : checkCheap 64 1 Q44B2.output tails 4 1 10 31 13 = true := by decide +kernel
theorem tail4f2 : checkCheap 64 1 Q44B2.output tails 4 2 10 31 13 = true := by decide +kernel
theorem local4 : checkLocal 64 1 44 10 Q44B2.output output tails 4 = true := by decide +kernel
#print axioms tail4f0
#print axioms tail4f1
#print axioms tail4f2
#print axioms local4
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U64

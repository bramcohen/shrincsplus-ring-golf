import Uniform2754PairedHighQ34B1U64DataPacked2752
import Uniform2754PairedHighQ34B2DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U64
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail2f0 : checkCheap 64 1 Q34B2.output tails 2 0 8 25 13 = true := by decide +kernel
theorem tail2f1 : checkCheap 64 1 Q34B2.output tails 2 1 8 25 13 = true := by decide +kernel
theorem tail2f2 : checkCheap 64 1 Q34B2.output tails 2 2 8 25 13 = true := by decide +kernel
theorem local2 : checkLocal 64 1 34 8 Q34B2.output output tails 2 = true := by decide +kernel
#print axioms tail2f0
#print axioms tail2f1
#print axioms tail2f2
#print axioms local2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U64

import Uniform2754PairedHighQ34B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail2f0 : checkCheap 16 10 (fastFinish 34) tails 2 0 8 25 13 = true := by decide +kernel
theorem tail2f1 : checkCheap 16 10 (fastFinish 34) tails 2 1 8 25 13 = true := by decide +kernel
theorem tail2f2 : checkCheap 16 10 (fastFinish 34) tails 2 2 8 25 13 = true := by decide +kernel
theorem local2 : checkLocal 16 10 34 8 (fastFinish 34) output tails 2 = true := by decide +kernel
#print axioms tail2f0
#print axioms tail2f1
#print axioms tail2f2
#print axioms local2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B10

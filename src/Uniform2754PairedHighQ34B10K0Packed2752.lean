import Uniform2754PairedHighQ34B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail0f0 : checkCheap 16 10 (fastFinish 34) tails 0 0 8 27 13 = true := by decide +kernel
theorem tail0f1 : checkCheap 16 10 (fastFinish 34) tails 0 1 8 27 13 = true := by decide +kernel
theorem tail0f2 : checkCheap 16 10 (fastFinish 34) tails 0 2 8 27 13 = true := by decide +kernel
theorem local0 : checkLocal 16 10 34 8 (fastFinish 34) output tails 0 = true := by decide +kernel
#print axioms tail0f0
#print axioms tail0f1
#print axioms tail0f2
#print axioms local0
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B10

import Uniform2754PairedHighQ34B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail1f0 : checkCheap 16 10 (fastFinish 34) tails 1 0 8 26 13 = true := by decide +kernel
theorem tail1f1 : checkCheap 16 10 (fastFinish 34) tails 1 1 8 26 13 = true := by decide +kernel
theorem tail1f2 : checkCheap 16 10 (fastFinish 34) tails 1 2 8 26 13 = true := by decide +kernel
theorem local1 : checkLocal 16 10 34 8 (fastFinish 34) output tails 1 = true := by decide +kernel
#print axioms tail1f0
#print axioms tail1f1
#print axioms tail1f2
#print axioms local1
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B10

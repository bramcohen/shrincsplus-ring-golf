import Uniform2754PairedHighQ34B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail3f0 : checkCheap 16 10 (fastFinish 34) tails 3 0 8 24 13 = true := by decide +kernel
theorem tail3f1 : checkCheap 16 10 (fastFinish 34) tails 3 1 8 24 13 = true := by decide +kernel
theorem tail3f2 : checkCheap 16 10 (fastFinish 34) tails 3 2 8 24 13 = true := by decide +kernel
theorem local3 : checkLocal 16 10 34 8 (fastFinish 34) output tails 3 = true := by decide +kernel
#print axioms tail3f0
#print axioms tail3f1
#print axioms tail3f2
#print axioms local3
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B10

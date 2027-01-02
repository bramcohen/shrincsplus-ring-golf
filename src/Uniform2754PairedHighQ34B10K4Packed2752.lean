import Uniform2754PairedHighQ34B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail4f0 : checkCheap 16 10 (fastFinish 34) tails 4 0 8 23 13 = true := by decide +kernel
theorem tail4f1 : checkCheap 16 10 (fastFinish 34) tails 4 1 8 23 13 = true := by decide +kernel
theorem tail4f2 : checkCheap 16 10 (fastFinish 34) tails 4 2 8 23 13 = true := by decide +kernel
theorem local4 : checkLocal 16 10 34 8 (fastFinish 34) output tails 4 = true := by decide +kernel
#print axioms tail4f0
#print axioms tail4f1
#print axioms tail4f2
#print axioms local4
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B10

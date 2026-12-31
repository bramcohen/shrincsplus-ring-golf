import Uniform2754PairedHighSplit
import Uniform2754PairedHighQ44B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail5f0 : checkCheap 16 10 (fastFinish 44) tails 5 0 10 30 13 = true := by decide +kernel
theorem tail5f1 : checkCheap 16 10 (fastFinish 44) tails 5 1 10 30 13 = true := by decide +kernel
theorem tail5f2 : checkCheap 16 10 (fastFinish 44) tails 5 2 10 30 13 = true := by decide +kernel
theorem part5x0 : piece 16 10 44 10 (fastFinish 44) output tails 5 0 = true := by decide +kernel
theorem part5x3 : piece 16 10 44 10 (fastFinish 44) output tails 5 3 = true := by decide +kernel
theorem part5x6 : piece 16 10 44 10 (fastFinish 44) output tails 5 6 = true := by decide +kernel
theorem local5 : checkLocal 16 10 44 10 (fastFinish 44) output tails 5 = true := joinPieces part5x0 part5x3 part5x6
#print axioms tail5f0
#print axioms tail5f1
#print axioms tail5f2
#print axioms part5x0
#print axioms part5x3
#print axioms part5x6
#print axioms local5
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B10

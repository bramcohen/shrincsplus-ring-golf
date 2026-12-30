import Uniform2754PairedHighSplit
import Uniform2754PairedHighMass
import Uniform2754PairedHighQ44B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail1f0 : Mass.checkFast 16 10 (fastFinish 44) tails 1 0 10 34 = true := by decide +kernel
theorem tail1f1 : Mass.checkFast 16 10 (fastFinish 44) tails 1 1 10 34 = true := by decide +kernel
theorem tail1f2 : Mass.checkFast 16 10 (fastFinish 44) tails 1 2 10 34 = true := by decide +kernel
theorem part1x0 : piece 16 10 44 10 (fastFinish 44) output tails 1 0 = true := by decide +kernel
theorem part1x3 : piece 16 10 44 10 (fastFinish 44) output tails 1 3 = true := by decide +kernel
theorem part1x6 : piece 16 10 44 10 (fastFinish 44) output tails 1 6 = true := by decide +kernel
theorem local1 : checkLocal 16 10 44 10 (fastFinish 44) output tails 1 = true := joinPieces part1x0 part1x3 part1x6
#print axioms tail1f0
#print axioms tail1f1
#print axioms tail1f2
#print axioms part1x0
#print axioms part1x3
#print axioms part1x6
#print axioms local1
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B10

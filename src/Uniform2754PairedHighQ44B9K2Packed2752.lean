import Uniform2754PairedHighSplit
import Uniform2754PairedHighMass
import Uniform2754PairedHighQ44B9DataPacked2752
import Uniform2754PairedHighQ44B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B9
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail2f0 : Mass.checkFast 16 9 Q44B10.output tails 2 0 10 33 = true := by decide +kernel
theorem tail2f1 : Mass.checkFast 16 9 Q44B10.output tails 2 1 10 33 = true := by decide +kernel
theorem tail2f2 : Mass.checkFast 16 9 Q44B10.output tails 2 2 10 33 = true := by decide +kernel
theorem part2x0 : piece 16 9 44 10 Q44B10.output output tails 2 0 = true := by decide +kernel
theorem part2x3 : piece 16 9 44 10 Q44B10.output output tails 2 3 = true := by decide +kernel
theorem part2x6 : piece 16 9 44 10 Q44B10.output output tails 2 6 = true := by decide +kernel
theorem local2 : checkLocal 16 9 44 10 Q44B10.output output tails 2 = true := joinPieces part2x0 part2x3 part2x6
#print axioms tail2f0
#print axioms tail2f1
#print axioms tail2f2
#print axioms part2x0
#print axioms part2x3
#print axioms part2x6
#print axioms local2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B9

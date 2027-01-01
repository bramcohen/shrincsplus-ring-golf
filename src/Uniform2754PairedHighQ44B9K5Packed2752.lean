import Uniform2754PairedHighSplit
import Uniform2754PairedHighMass
import Uniform2754PairedHighQ44B9DataPacked2752
import Uniform2754PairedHighQ44B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B9
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail5f0 : Mass.checkFast 16 9 Q44B10.output tails 5 0 10 30 = true := by decide +kernel
theorem tail5f1 : Mass.checkFast 16 9 Q44B10.output tails 5 1 10 30 = true := by decide +kernel
theorem tail5f2 : Mass.checkFast 16 9 Q44B10.output tails 5 2 10 30 = true := by decide +kernel
theorem part5x0 : piece 16 9 44 10 Q44B10.output output tails 5 0 = true := by decide +kernel
theorem part5x3 : piece 16 9 44 10 Q44B10.output output tails 5 3 = true := by decide +kernel
theorem part5x6 : piece 16 9 44 10 Q44B10.output output tails 5 6 = true := by decide +kernel
theorem local5 : checkLocal 16 9 44 10 Q44B10.output output tails 5 = true := joinPieces part5x0 part5x3 part5x6
#print axioms tail5f0
#print axioms tail5f1
#print axioms tail5f2
#print axioms part5x0
#print axioms part5x3
#print axioms part5x6
#print axioms local5
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B9

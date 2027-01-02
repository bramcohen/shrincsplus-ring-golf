import Uniform2754PairedHighSplit
import Uniform2754PairedHighMass
import Uniform2754PairedHighQ44B9DataPacked2752
import Uniform2754PairedHighQ44B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B9
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail3f0 : Mass.checkFast 16 9 Q44B10.output tails 3 0 10 32 = true := by decide +kernel
theorem tail3f1 : Mass.checkFast 16 9 Q44B10.output tails 3 1 10 32 = true := by decide +kernel
theorem tail3f2 : Mass.checkFast 16 9 Q44B10.output tails 3 2 10 32 = true := by decide +kernel
theorem part3x0 : piece 16 9 44 10 Q44B10.output output tails 3 0 = true := by decide +kernel
theorem part3x3 : piece 16 9 44 10 Q44B10.output output tails 3 3 = true := by decide +kernel
theorem part3x6 : piece 16 9 44 10 Q44B10.output output tails 3 6 = true := by decide +kernel
theorem local3 : checkLocal 16 9 44 10 Q44B10.output output tails 3 = true := joinPieces part3x0 part3x3 part3x6
#print axioms tail3f0
#print axioms tail3f1
#print axioms tail3f2
#print axioms part3x0
#print axioms part3x3
#print axioms part3x6
#print axioms local3
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B9

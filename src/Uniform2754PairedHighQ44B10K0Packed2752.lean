import Uniform2754PairedHighSplit
import Uniform2754PairedHighMass
import Uniform2754PairedHighQ44B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail0f0 : Mass.checkFast 16 10 (fastFinish 44) tails 0 0 10 35 = true := by decide +kernel
theorem tail0f1 : Mass.checkFast 16 10 (fastFinish 44) tails 0 1 10 35 = true := by decide +kernel
theorem tail0f2 : Mass.checkFast 16 10 (fastFinish 44) tails 0 2 10 35 = true := by decide +kernel
theorem part0x0 : piece 16 10 44 10 (fastFinish 44) output tails 0 0 = true := by decide +kernel
theorem part0x3 : piece 16 10 44 10 (fastFinish 44) output tails 0 3 = true := by decide +kernel
theorem part0x6 : piece 16 10 44 10 (fastFinish 44) output tails 0 6 = true := by decide +kernel
theorem local0 : checkLocal 16 10 44 10 (fastFinish 44) output tails 0 = true := joinPieces part0x0 part0x3 part0x6
#print axioms tail0f0
#print axioms tail0f1
#print axioms tail0f2
#print axioms part0x0
#print axioms part0x3
#print axioms part0x6
#print axioms local0
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B10

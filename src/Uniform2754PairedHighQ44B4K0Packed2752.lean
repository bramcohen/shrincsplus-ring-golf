import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ44B4DataPacked2752
import Uniform2754PairedHighQ44B5DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B4
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
private abbrev T (f : Nat) := Mass.checkFast 16 4 Q44B5.output tails 0 f 10 35 = true
theorem t0f1 : T 1 := by decide +kernel
theorem t0f2 : T 2 := by decide +kernel
theorem pair0 : checkPair 16 4 44 10 Q44B5.output output tails 0 = true := by decide +kernel
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B4

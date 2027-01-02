import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ44B1U16DataPacked2752
import Uniform2754PairedHighQ44B2DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U16
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
private abbrev T (f : Nat) := Mass.checkFast 16 1 Q44B2.output tails 4 f 10 31 = true
theorem t4f1 : T 1 := by decide +kernel
theorem t4f2 : T 2 := by decide +kernel
theorem pair4 : checkPair 16 1 44 10 Q44B2.output output tails 4 = true := by decide +kernel
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U16

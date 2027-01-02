import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ34B1U32DataPacked2752
import Uniform2754PairedHighQ34B2DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U32
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
private abbrev T (f : Nat) := Mass.checkFast 32 1 Q34B2.output tails 1 f 8 26 = true
theorem t1f1 : T 1 := by decide +kernel
theorem t1f2 : T 2 := by decide +kernel
theorem pair1 : checkPair 32 1 34 8 Q34B2.output output tails 1 = true := by decide +kernel
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U32

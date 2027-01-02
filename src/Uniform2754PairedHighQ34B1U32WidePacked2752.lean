import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ34B1U32DataPacked2752
import Uniform2754PairedHighQ34B2DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U32
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
private abbrev B (i : Nat) := runHit (sharedBroad 32 1 34 Q34B2.output) wideWord 0 35 i = true
theorem w1 : B 1 := by decide +kernel
theorem w2 : B 2 := by decide +kernel
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U32

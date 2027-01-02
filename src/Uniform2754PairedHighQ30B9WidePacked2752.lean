import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ30B9DataPacked2752
import Uniform2754PairedHighQ30B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B9
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
private abbrev B (i : Nat) := runHit (sharedBroad 16 9 30 Q30B10.output) wideWord 0 31 i = true
theorem w1 : B 1 := by decide +kernel
theorem w2 : B 2 := by decide +kernel
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B9

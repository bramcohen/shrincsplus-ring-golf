import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ44B5DataPacked2752
import Uniform2754PairedHighQ44B6DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B5
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
private abbrev B (i : Nat) := runHit (sharedBroad 16 5 44 Q44B6.output) wideWord 0 45 i = true
theorem w1 : B 1 := by decide +kernel
theorem w2 : B 2 := by decide +kernel
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B5

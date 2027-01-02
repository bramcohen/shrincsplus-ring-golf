import Uniform2754PairedHighQ30B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
private abbrev B (i : Nat) := runHit (sharedBroad 16 10 30 (fastFinish 30)) wideWord 0 31 i = true
theorem broad0 : B 0 := by decide +kernel
theorem broad1 : B 1 := by decide +kernel
theorem broad2 : B 2 := by decide +kernel
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B10

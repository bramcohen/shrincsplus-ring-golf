import Uniform2754PairedHighCaps
import Uniform2754PairedHighQ30B1U16DataPacked2752
import Uniform2754PairedHighQ30B1U32DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30Entry
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps (startsAt)
noncomputable section
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
def starts16 : List Nat := startsAt 0 30
def entry16 := (List.range 31).all fun n => (List.range 2).all fun f =>
  decide (sharing registered 16 0 (memo Q30B1U16.output) false false f n 0 0 0 0 ≤ starts16.getD n 0)
theorem ok16 : entry16 = true := by decide +kernel
def starts32 : List Nat := startsAt 1 30
def entry32 := (List.range 31).all fun n => (List.range 2).all fun f =>
  decide (sharing registered 32 0 (memo Q30B1U32.output) false false f n 0 0 0 0 ≤ starts32.getD n 0)
theorem ok32 : entry32 = true := by decide +kernel
#print axioms ok16
#print axioms ok32
end
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30Entry

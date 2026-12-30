import Uniform2754PairedHighCaps
import Uniform2754PairedHighQ44B1U16DataPacked2752
import Uniform2754PairedHighQ44B1U32DataPacked2752
import Uniform2754PairedHighQ44B1U64DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44Entry
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps (startsAt)
noncomputable section
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
def starts16 : List Nat := startsAt 0 44
def entry16 := (List.range 45).all fun n => (List.range 2).all fun f =>
  decide (sharing registered 16 0 (memo Q44B1U16.output) false false f n 0 0 0 0 ≤ starts16.getD n 0)
theorem ok16 : entry16 = true := by decide +kernel
def starts32 : List Nat := startsAt 1 44
def entry32 := (List.range 45).all fun n => (List.range 2).all fun f =>
  decide (sharing registered 32 0 (memo Q44B1U32.output) false false f n 0 0 0 0 ≤ starts32.getD n 0)
theorem ok32 : entry32 = true := by decide +kernel
def starts64 : List Nat := startsAt 2 44
def entry64 := (List.range 45).all fun n => (List.range 2).all fun f =>
  decide (sharing registered 64 0 (memo Q44B1U64.output) false false f n 0 0 0 0 ≤ starts64.getD n 0)
theorem ok64 : entry64 = true := by decide +kernel
#print axioms ok16
#print axioms ok32
#print axioms ok64
end
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44Entry

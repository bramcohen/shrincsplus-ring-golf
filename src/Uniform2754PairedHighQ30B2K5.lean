import Uniform2754PairedHighQ30B2Data
import Uniform2754PairedHighQ30B3Data
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B2
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail5f0 : checkCheap 16 2 Q30B3.output tails 5 0 8 18 13 = true := by decide +kernel
theorem tail5f1 : checkCheap 16 2 Q30B3.output tails 5 1 8 18 13 = true := by decide +kernel
theorem tail5f2 : checkCheap 16 2 Q30B3.output tails 5 2 8 18 13 = true := by decide +kernel
theorem local5 : checkLocal 16 2 30 8 Q30B3.output output tails 5 = true := by decide +kernel
#print axioms local5
#print axioms tail5f2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B2

import Uniform2754PairedHighQ30B2DataPacked2752
import Uniform2754PairedHighQ30B3DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B2
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail3f0 : checkCheap 16 2 Q30B3.output tails 3 0 8 20 13 = true := by decide +kernel
theorem tail3f1 : checkCheap 16 2 Q30B3.output tails 3 1 8 20 13 = true := by decide +kernel
theorem tail3f2 : checkCheap 16 2 Q30B3.output tails 3 2 8 20 13 = true := by decide +kernel
theorem local3 : checkLocal 16 2 30 8 Q30B3.output output tails 3 = true := by decide +kernel
#print axioms tail3f0
#print axioms tail3f1
#print axioms tail3f2
#print axioms local3
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B2

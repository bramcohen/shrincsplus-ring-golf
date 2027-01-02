import Uniform2754PairedHighQ30B2DataPacked2752
import Uniform2754PairedHighQ30B3DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B2
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail2f0 : checkCheap 16 2 Q30B3.output tails 2 0 8 21 13 = true := by decide +kernel
theorem tail2f1 : checkCheap 16 2 Q30B3.output tails 2 1 8 21 13 = true := by decide +kernel
theorem tail2f2 : checkCheap 16 2 Q30B3.output tails 2 2 8 21 13 = true := by decide +kernel
theorem local2 : checkLocal 16 2 30 8 Q30B3.output output tails 2 = true := by decide +kernel
#print axioms tail2f0
#print axioms tail2f1
#print axioms tail2f2
#print axioms local2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B2

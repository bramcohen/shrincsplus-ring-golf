import Uniform2754PairedHighMass
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Mass
set_option maxHeartbeats 400000000
set_option maxRecDepth 85000
theorem test3a : test 3 false = true := by decide +kernel
theorem test3b : test 3 true = true := by decide +kernel
#print axioms test3a
end Alias29.PairLite.Tape.P2Kernel.Tile.Mass

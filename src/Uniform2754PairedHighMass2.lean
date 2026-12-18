import Uniform2754PairedHighMass
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Mass
set_option maxHeartbeats 400000000
set_option maxRecDepth 85000
theorem test2a : test 2 false = true := by decide +kernel
theorem test2b : test 2 true = true := by decide +kernel
#print axioms test2a
end Alias29.PairLite.Tape.P2Kernel.Tile.Mass

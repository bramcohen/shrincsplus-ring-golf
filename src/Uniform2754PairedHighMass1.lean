import Uniform2754PairedHighMass
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Mass
set_option maxHeartbeats 400000000
set_option maxRecDepth 85000
theorem test1a : test 1 false = true := by decide +kernel
theorem test1b : test 1 true = true := by decide +kernel
#print axioms test1a
end Alias29.PairLite.Tape.P2Kernel.Tile.Mass

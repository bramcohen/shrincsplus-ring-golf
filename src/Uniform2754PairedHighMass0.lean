import Uniform2754PairedHighMass
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Mass
set_option maxHeartbeats 400000000
set_option maxRecDepth 85000
theorem test0a : test 0 false = true := by decide +kernel
theorem test0b : test 0 true = true := by decide +kernel
#print axioms test0a
end Alias29.PairLite.Tape.P2Kernel.Tile.Mass

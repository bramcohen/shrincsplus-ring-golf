import Uniform2754ChainCompactHighFast
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Compact.ClosedGenerated
set_option maxHeartbeats 650000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1200000
set_option Elab.async false
def sQ30B10 : Sheet := (eval% buildFast 16 10 30 8 (terminal 30))
def sQ30B9 : Sheet := (eval% buildFast 16 9 30 8 (output 10 sQ30B10))
end Alias29.PairLite.Tape.P2Kernel.Tile.Compact.ClosedGenerated

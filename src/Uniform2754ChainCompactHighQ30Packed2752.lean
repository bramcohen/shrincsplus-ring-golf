import Uniform2754ChainCompactHighFast
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Compact.PackedCandidate
set_option maxHeartbeats 650000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1200000
set_option Elab.async false
def sQ30B10 : Sheet := (eval% buildFast 16 10 30 8 (terminal 30))
def sQ30B9 : Sheet := (eval% buildFast 16 9 30 8 (output 10 sQ30B10))
def sQ30B8 : Sheet := (eval% buildFast 16 8 30 8 (output 9 sQ30B9))
def sQ30B7 : Sheet := (eval% buildFast 16 7 30 8 (output 8 sQ30B8))
def sQ30B6 : Sheet := (eval% buildFast 16 6 30 8 (output 7 sQ30B7))
def sQ30B5 : Sheet := (eval% buildFast 16 5 30 8 (output 6 sQ30B6))
def sQ30B4 : Sheet := (eval% buildFast 16 4 30 8 (output 5 sQ30B5))
def sQ30B3 : Sheet := (eval% buildFast 16 3 30 8 (output 4 sQ30B4))
def sQ30B2 : Sheet := (eval% buildFast 16 2 30 8 (output 3 sQ30B3))
def sQ30B1U16 : Sheet := (eval% buildFast 16 1 30 8 (output 2 sQ30B2))
def sQ30B1U32 : Sheet := (eval% buildFast 32 1 30 8 (output 2 sQ30B2))
end Alias29.PairLite.Tape.P2Kernel.Tile.Compact.PackedCandidate

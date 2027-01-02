import Uniform2754ChainCompactHighFast
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Compact.PackedCandidate
set_option maxHeartbeats 650000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1200000
set_option Elab.async false
def sQ44B10 : Sheet := (eval% buildFast 16 10 44 10 (terminal 44))
def sQ44B9 : Sheet := (eval% buildFast 16 9 44 10 (output 10 sQ44B10))
def sQ44B8 : Sheet := (eval% buildFast 16 8 44 10 (output 9 sQ44B9))
def sQ44B7 : Sheet := (eval% buildFast 16 7 44 10 (output 8 sQ44B8))
def sQ44B6 : Sheet := (eval% buildFast 16 6 44 10 (output 7 sQ44B7))
def sQ44B5 : Sheet := (eval% buildFast 16 5 44 10 (output 6 sQ44B6))
def sQ44B4 : Sheet := (eval% buildFast 16 4 44 10 (output 5 sQ44B5))
def sQ44B3 : Sheet := (eval% buildFast 16 3 44 10 (output 4 sQ44B4))
def sQ44B2 : Sheet := (eval% buildFast 16 2 44 10 (output 3 sQ44B3))
def sQ44B1U16 : Sheet := (eval% buildFast 16 1 44 10 (output 2 sQ44B2))
def sQ44B1U32 : Sheet := (eval% buildFast 32 1 44 10 (output 2 sQ44B2))
def sQ44B1U64 : Sheet := (eval% buildFast 64 1 44 10 (output 2 sQ44B2))
end Alias29.PairLite.Tape.P2Kernel.Tile.Compact.PackedCandidate

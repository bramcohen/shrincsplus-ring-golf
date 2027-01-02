import Uniform2754ChainCompactHighFast
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Compact.PackedCandidate
set_option maxHeartbeats 650000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1200000
set_option Elab.async false
def sQ34B10 : Sheet := (eval% buildFast 16 10 34 8 (terminal 34))
def sQ34B9 : Sheet := (eval% buildFast 16 9 34 8 (output 10 sQ34B10))
def sQ34B8 : Sheet := (eval% buildFast 16 8 34 8 (output 9 sQ34B9))
def sQ34B7 : Sheet := (eval% buildFast 16 7 34 8 (output 8 sQ34B8))
def sQ34B6 : Sheet := (eval% buildFast 16 6 34 8 (output 7 sQ34B7))
def sQ34B5 : Sheet := (eval% buildFast 16 5 34 8 (output 6 sQ34B6))
def sQ34B4 : Sheet := (eval% buildFast 16 4 34 8 (output 5 sQ34B5))
def sQ34B3 : Sheet := (eval% buildFast 16 3 34 8 (output 4 sQ34B4))
def sQ34B2 : Sheet := (eval% buildFast 16 2 34 8 (output 3 sQ34B3))
def sQ34B1U16 : Sheet := (eval% buildFast 16 1 34 8 (output 2 sQ34B2))
def sQ34B1U32 : Sheet := (eval% buildFast 32 1 34 8 (output 2 sQ34B2))
def sQ34B1U64 : Sheet := (eval% buildFast 64 1 34 8 (output 2 sQ34B2))
end Alias29.PairLite.Tape.P2Kernel.Tile.Compact.PackedCandidate

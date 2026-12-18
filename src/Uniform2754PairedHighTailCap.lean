import Uniform2754PairedHighTileKernel
namespace Alias29.PairLite.Tape.P2Kernel.Tile
open FastRows
def upper (u b : Nat) (B : Rates) (f k d : Nat) :=
  let mass := capital registered u b k d false (decide (f=2))
  let g := reducedGain B f
  roundUp (mass * canon (k+d) (fun s => acc (flat g) ((s+1)*6))) (unit b (k+d))
def quickTail (u b : Nat) (B : Rates) (f k d cutoff : Nat) :=
  if d < cutoff then arrival u b B f k d else upper u b B f k d
def checkCheap (u b : Nat) (B : Rates) (A : Arrivals) (k f lo n cutoff : Nat) :=
  (List.range n).all fun j => decide (quickTail u b B f k (lo+j) cutoff ≤ A f k (lo+j))
end Alias29.PairLite.Tape.P2Kernel.Tile

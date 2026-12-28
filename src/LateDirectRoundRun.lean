import LateDirectLevelRun
import LateDirectSumRun

namespace Uniform2754.LateProduct.Fast.Bank.Run.Span

def readPrice (word j s : Nat) :=
  arg ((word >>> (9+18*(tri j+s))) &&& 262143) fun c =>
  if c=0 then 0 else (8192+(c &&& 8191)) <<< ((c >>> 13)+(word &&& 511))

def rowTest (U : Levels) (n p word j : Nat) :=
  every (fun s => decide (pool (U.read p) n p j s ≤ readPrice word j s)) (j+1)

def scan (U : Levels) (n p word a z : Nat) :=
  every (fun r => rowTest U n p word (a+r)) (z-a)

def rounded (U : Levels) (n b : Nat) (words : Nat → Nat) : Ends where
  fine c := fine (U.read (4*b+c)) n (4*b+c)
  pool c := readPrice (words c)

end Uniform2754.LateProduct.Fast.Bank.Run.Span

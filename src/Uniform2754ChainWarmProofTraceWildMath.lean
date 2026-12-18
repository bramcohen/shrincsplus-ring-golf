import Uniform2754ChainWarmProofTraceWildTable

namespace WarmCore.Token
set_option maxRecDepth 32000
set_option maxHeartbeats 80000000

def comb (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => comb n j * (n-j) / (j+1)

def scatter (n h y : Nat) :=
  comb (min n 2) h * 4^h * (comb (n-min n 2) y * 2^y)

def accumulate (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => accumulate f j + f j

def component (q l : Nat) (M : Nat → Nat → Nat) :=
  accumulate (fun h => accumulate (fun y =>
      if h+y < 26 then scatter (q-l) h y * M l (h+y) else 0)
      (q-l-min (q-l) 2+1)) (min (q-l) 2+1)

def replay (q : Nat) (v w : Row) := accumulate (fun l => w l * v l) (q+1)

def hasRow (q : Nat) (M : Ledger) (l : Nat) (t : Tag) :=
  component q l (packed M) == t.1 && component q l (totalAt M) == t.2

def correct (q : Nat) (M : Ledger) := allBefore (fun l t => hasRow q M l t = true) (q+1)

def dot (q : Nat) (v : Cached) (w : Row) (out : Nat) :=
  replay q (fun l => (v l).1) w == out && decide (replay q (fun l => (v l).2) w < large)

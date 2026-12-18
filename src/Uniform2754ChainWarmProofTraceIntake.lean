import Uniform2754ChainWarmProofTracePacketCached

namespace WarmCore.Intake
open Token
set_option exponentiation.threshold 65536

abbrev Samples := Nat → Nat → Nat → Nat → Nat → Nat → Nat

/-- The third and fourth arguments of feed are the first- and second-age headcounts.
    g and G describe survivors, so the inverse transition adds t and h. -/
def feed (v : Samples) (l i g F G n t h : Nat) :=
  if 1 < G+h then 0 else
    comb (G+h) h * 4^h * (comb (g+t-(G+h)) (t-h) * 2^(t-h)) *
      v (l-n) i (g+t) F (G+h) (n-t)

def entries (v : Samples) (l i g F G n t : Nat) :=
  accumulate (feed v l i g F G n t) (min t 1+1)

def dot (l : Nat) (W A : Sheet) :=
  accumulate (fun n => accumulate (fun t => W n t * A n t) (n+1)) (l+1)

def pass (l : Nat) (W A B : Sheet) (r : Nat) :=
  decide (dot l W A + 2^500 ≤ large) && Packet.fee l (dot l W B) == r

import Uniform2754ChainWarmProofTraceLagKernel
namespace WarmCore.Intake.Light.Lag
open WarmCore.Token
set_option maxHeartbeats 50000000
set_option maxRecDepth 35000

abbrev PriceBook := Nat → Nat → Nat

def weighted (q d count p lag a h : Nat) (B : PriceBook) (s : Point) :=
  let n := count-s.k
  if s.k ≤ count ∧ n < 26 then
    route s.g s.c s.G s.C (q-(s.k+s.i+s.g+s.c)) n fun t u b z =>
      B n t * late q count s.i (s.g-t) (s.c-b) s.F (s.G-u) (s.C-z) p lag a h d
  else 0

def full (q d count p lag a h : Nat) (R : List (Point × Nat)) (B : PriceBook) :=
  (R.map (fun v => v.2 * weighted q d count p lag a h B v.1)).sum

def lane (B : Cube) (count i : Nat) : PriceBook :=
  fun n t => price B (i/(count+1)+1) count n t (i%(count+1))

def packet (B : Cube) (count r radix : Nat) : PriceBook :=
  fun n t => accumulate (fun i => radix^i * lane B count i n t) r

def batch (B : Cube) (q d count p lag a h : Nat) (R : List (Point × Nat)) (r radix : Nat) :=
  full q d count p lag a h R (packet B count r radix)

import Uniform2754ChainWarmProofTraceLagMoment
namespace WarmCore.Intake.Light.Lag
open WarmCore.Token

def cohort (q k : Nat) (W : Occupancy) :=
  (List.range (q-k+1)).flatMap fun i => row q k i W

def beam (q d count a h : Nat) (R : List (Point × Nat)) (y radix T : Nat) :=
  (R.map (fun v => v.2 * earlyPack radix y q d count a h (fun _ t => T^t) v.1)).sum

def gather (B : Cube) (q d count a h : Nat) (R : List (Point × Nat)) (k r y radix : Nat) :=
  let n := count-k
  let T := radix^(q-(count+a)+1)
  let z := beam q d count a h R y radix T
  accumulate (fun t => (z/T^t%T) * packet B count r T n t) (n+1)

def channel (B : Cube) (q d count a h : Nat) (W : Occupancy) (r y radix : Nat) :=
  accumulate (fun k => gather B q d count a h (cohort q k W) k r y radix) (count+1)

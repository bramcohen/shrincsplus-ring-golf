import Uniform2754ChainWarmProofTraceIntake

/-! UNTESTED. At the root entry `g = G = t = h = 0` the transition weight of `feed` is `comb 0 0 * 4^0 * (comb 0 0 * 2^0) = 1`
and the guard `1 < G+h` is false, so `feed v l i 0 F 0 n 0 0 = v (l-n) i 0 F 0 n`: it is the sample at `l-n` itself, for any
sample table `v`. No `sorry`. -/
namespace WarmCore.Intake
open Token

theorem feed_root (v : Samples) (l i F n : Nat) :
    feed v l i 0 F 0 n 0 0 = v (l-n) i 0 F 0 n := by
  unfold feed
  simp [comb]

#print axioms feed_root
end WarmCore.Intake

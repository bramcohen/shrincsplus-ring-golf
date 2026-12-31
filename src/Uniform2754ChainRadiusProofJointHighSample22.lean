import Mathlib.Tactic.Eval
import Uniform2754ChainRadiusProofJointHighJet22
namespace RadiusMini.High
open RadiusMini.Trial
set_option maxRecDepth 44000
set_option maxHeartbeats 350000000
set_option exponentiation.threshold 1500000

def tariff (b s p D y γ : Nat) :=
  let unit := 2^500*(2^42)^44*den*2048^88
  (weight b s p D y γ * 2^320 + unit - 1) / unit

def sampleHigh := eval% (tariff 16 6 1 13 1 1)
theorem high_ok : verified 16 6 1 13 1 1 sampleHigh := by unfold verified;decide +kernel
#print axioms high_ok
end RadiusMini.High

import Mathlib.Tactic.Eval
import Uniform2754ChainRadiusProofJointSolo22
namespace RadiusMini.Extended
set_option maxHeartbeats 240000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1500000

def solo2x4 : List Nat := eval% (let lo := RadiusMini.Extended.isolated 2 4 false; let hi := RadiusMini.Extended.isolated 2 4 true; (List.range 23).map fun i => if i ≤ 12 then lo[i]! else hi[i]!)

theorem cert2x4 : exactSingle 2 4 solo2x4 := by
  unfold exactSingle
  decide +kernel
#print axioms cert2x4
end RadiusMini.Extended

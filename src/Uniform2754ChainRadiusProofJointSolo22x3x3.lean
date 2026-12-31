import Mathlib.Tactic.Eval
import Uniform2754ChainRadiusProofJointSolo22
namespace RadiusMini.Extended
set_option maxHeartbeats 240000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1500000

def solo3x3 : List Nat := eval% (let lo := RadiusMini.Extended.isolated 3 3 false; let hi := RadiusMini.Extended.isolated 3 3 true; (List.range 23).map fun i => if i ≤ 12 then lo[i]! else hi[i]!)

theorem cert3x3 : exactSingle 3 3 solo3x3 := by
  unfold exactSingle
  decide +kernel
#print axioms cert3x3
end RadiusMini.Extended

import Mathlib.Tactic.Eval
import Uniform2754ChainRadiusProofJointExpanded22
namespace RadiusMini.Extended
open RadiusMini.Card
set_option maxHeartbeats 250000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1500000

def full15 : List Nat := eval% (let hi := RadiusMini.Extended.largeForecast 15 true; (List.range 23).map fun i => hi[i]!)
theorem head22 :
    fold22 22 (2^1440) true (slots22 15) 22 = full15[22]?.getD 0 := by decide +kernel
#print axioms head22
end RadiusMini.Extended

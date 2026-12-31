import Mathlib.Tactic.Eval
import Uniform2754ChainRadiusProofJointExpanded22
namespace RadiusMini.Extended
open RadiusMini.Card
set_option maxHeartbeats 350000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1500000
def full5 : List Nat := eval% (let hi := RadiusMini.Extended.largeForecast 5 true; (List.range 23).map fun i => hi[i]!)

theorem exact5 : ∀ i : Fin 8,
    fold22 22 (2^1440) true (slots22 5) (15+i.val) =
      full5[15+i.val]?.getD 0 := by decide +kernel
#print axioms exact5
end RadiusMini.Extended

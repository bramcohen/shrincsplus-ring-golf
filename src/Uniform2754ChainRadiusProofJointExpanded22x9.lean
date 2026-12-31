import Mathlib.Tactic.Eval
import Uniform2754ChainRadiusProofJointExpanded22
namespace RadiusMini.Extended
open RadiusMini.Card
set_option maxHeartbeats 350000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1500000
def full9 : List Nat := eval% (let hi := RadiusMini.Extended.largeForecast 9 true; (List.range 23).map fun i => hi[i]!)

theorem exact9 : ∀ i : Fin 8,
    fold22 22 (2^1440) true (slots22 9) (15+i.val) =
      full9[15+i.val]?.getD 0 := by decide +kernel
#print axioms exact9
end RadiusMini.Extended

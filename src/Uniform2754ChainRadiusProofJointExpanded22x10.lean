import Uniform2754ChainRadiusProofJointExpanded22
namespace RadiusMini.Extended
open RadiusMini.Card
set_option maxHeartbeats 350000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1500000
def full10 : List Nat := terminalLongWords 10

theorem exact10 : ∀ i : Fin 8,
    fold22 22 (2^1440) true (slots22 10) (15+i.val) =
      full10[15+i.val]?.getD 0 := by decide +kernel
#print axioms exact10
end RadiusMini.Extended

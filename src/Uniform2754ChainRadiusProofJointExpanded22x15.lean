import Uniform2754ChainRadiusProofJointExpanded22
namespace RadiusMini.Extended
open RadiusMini.Card
set_option exponentiation.threshold 1500000
set_option maxHeartbeats 350000000
set_option maxRecDepth 40000
section
def full15 : List Nat := eval% longWords 15
theorem head22 :
    fold22 22 (2^1440) true (slots22 15) 22 = full15[22]?.getD 0 := by decide +kernel
#print axioms head22
end

theorem exact15 : ∀ i : Fin 8,
    fold22 22 (2^1440) true (slots22 15) (15+i.val) =
      full15[15+i.val]?.getD 0 := by decide +kernel
#print axioms exact15
end RadiusMini.Extended

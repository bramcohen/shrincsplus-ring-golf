import Uniform2754ChainRadiusProofJointFold22
namespace RadiusMini.Card
set_option maxHeartbeats 250000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1500000

theorem fitLong : ∀ m : Fin 16, ∀ n : Fin 23,
    fold22 22 1 true (slots22 m) n.val < 2^1440 := by decide +kernel
#print axioms fitLong
end RadiusMini.Card

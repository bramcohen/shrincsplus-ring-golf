import Uniform2754ChainRadiusProofJointSolo22
namespace RadiusMini.Extended
set_option maxHeartbeats 240000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1500000

def solo2x2 : List Nat := eval% isolatedLongList 2 2

theorem cert2x2 : exactSingle 2 2 solo2x2 := by
  unfold exactSingle
  decide +kernel
#print axioms cert2x2
end RadiusMini.Extended

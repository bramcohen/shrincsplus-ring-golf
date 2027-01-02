import Uniform2754ChainRadiusProofJointSolo22
namespace RadiusMini.Extended
set_option maxHeartbeats 240000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1500000

def solo2x4 : List Nat := eval% isolatedLongList 2 4

theorem cert2x4 : exactSingle 2 4 solo2x4 := by
  unfold exactSingle
  decide +kernel
#print axioms cert2x4
end RadiusMini.Extended

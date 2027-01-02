import Uniform2754ChainRadiusProofJointSolo22
namespace RadiusMini.Extended
set_option maxHeartbeats 240000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1500000

def solo3x1 : List Nat := eval% isolatedLongList 3 1

theorem cert3x1 : exactSingle 3 1 solo3x1 := by
  unfold exactSingle
  decide +kernel
#print axioms cert3x1
end RadiusMini.Extended

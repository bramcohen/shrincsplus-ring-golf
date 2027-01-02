import Uniform2754ChainRadiusProofJointSolo22
namespace RadiusMini.Extended
set_option maxHeartbeats 240000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1500000

def solo3x0 : List Nat := eval% isolatedLongList 3 0

theorem cert3x0 : exactSingle 3 0 solo3x0 := by
  unfold exactSingle
  decide +kernel
#print axioms cert3x0
end RadiusMini.Extended

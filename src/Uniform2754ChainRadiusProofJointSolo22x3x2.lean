import Uniform2754ChainRadiusProofJointSolo22
namespace RadiusMini.Extended
set_option maxHeartbeats 240000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1500000

def solo3x2 : List Nat := eval% isolatedLongList 3 2

theorem cert3x2 : exactSingle 3 2 solo3x2 := by
  unfold exactSingle
  decide +kernel
#print axioms cert3x2
end RadiusMini.Extended

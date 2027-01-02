import Uniform2754ChainRadiusProofJointSolo22
namespace RadiusMini.Extended
set_option maxHeartbeats 240000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1500000

def solo3x10 : List Nat := eval% isolatedLongList 3 10

theorem cert3x10 : exactSingle 3 10 solo3x10 := by
  unfold exactSingle
  decide +kernel
#print axioms cert3x10
end RadiusMini.Extended

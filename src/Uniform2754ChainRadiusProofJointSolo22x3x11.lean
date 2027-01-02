import Uniform2754ChainRadiusProofJointSolo22
namespace RadiusMini.Extended
set_option maxHeartbeats 240000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1500000

def solo3x11 : List Nat := eval% isolatedLongList 3 11

theorem cert3x11 : exactSingle 3 11 solo3x11 := by
  unfold exactSingle
  decide +kernel
#print axioms cert3x11
end RadiusMini.Extended

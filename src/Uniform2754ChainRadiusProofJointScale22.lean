import Uniform2754ChainRadiusProofJointTrial22
namespace RadiusMini.Trial
open WarmMini
set_option maxHeartbeats 36000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 320000
def frontSum (D y z : Nat) :=
 add (D-y) fun r =>
  first (y+r) (z+r) * (mulDown (z+r) r / mulDown r r) *
  mulDown (D-y) r * (2^42)^(D-y-r)
end RadiusMini.Trial

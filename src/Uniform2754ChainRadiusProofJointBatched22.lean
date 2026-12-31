import Uniform2754ChainRadiusProofJointCached22
namespace RadiusMini.Trial
open WarmMini
set_option maxHeartbeats 200000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 320000
def revFront (B D y : Nat) := add y fun z => frontSum D y z * B^(y-z)
def base := 2^6400
end RadiusMini.Trial

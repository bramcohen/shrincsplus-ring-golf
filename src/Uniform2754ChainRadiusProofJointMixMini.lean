import Uniform2754ChainRadiusProofJointMini
namespace RadiusMini
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 100000
def mixedCold : List Group :=
  [⟨9,1,1,0,1⟩,⟨3,1,2,0,1⟩,⟨1,1,4,0,1⟩,⟨1,1,8,0,1⟩,
   ⟨8,2,2,0,1⟩,⟨1,4,4,0,1⟩,⟨1,8,8,0,1⟩]
def mixedHot (entry : Nat) : List Group :=
  [⟨2,2,2,1,1⟩,⟨1,4,4,1,1⟩,⟨1,entry,8,1,1⟩]
theorem mixed28 :
    limb radix (pack 29 radix mixedCold) 207 = 875618556204 ∧
    limb radix (pack 28 radix (mixedHot 8)) 59 = 528 ∧
    limb radix (pack 28 radix (mixedHot 0)) 59 = 368 := by decide +kernel
#print axioms mixed28
end RadiusMini


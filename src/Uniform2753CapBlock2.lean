import Uniform2753CapCheck
namespace ShrincsGolfCandidate.Match.Num
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option maxHeartbeats 4000000
theorem cert1_4_46 : byModulus 54 185 384 28157 3161 95 46 = true := by decide +kernel
theorem cert1_5_46 : byModulus 32 112 184 29189 3149 95 46 = true := by decide +kernel
theorem cert1_6_46 : byModulus 16 75 111 40347 3366 95 46 = true := by decide +kernel
theorem cert1_7_46 : byModulus 16 68 74 36224 3298 95 46 = true := by decide +kernel
theorem cert2_0_52 : byModulus 90 10988 1328198 962171 4074 510 52 = true := by decide +kernel
theorem cert2_1_52 : byModulus 512 2482 10987 28464 3790 95 52 = true := by decide +kernel
end ShrincsGolfCandidate.Match.Num

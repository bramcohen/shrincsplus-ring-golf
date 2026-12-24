import Uniform2753CapCheck
namespace ShrincsGolfCandidate.Match.Num
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option maxHeartbeats 4000000
theorem cert3_1_140 : byModulus 256 1492 7182 44518 3642 95 140 = true := by decide +kernel
theorem cert3_1_100 : byModulus 256 1490 7182 44267 3645 95 100 = true := by decide +kernel
theorem cert3_2_140 : byModulus 128 543 1491 35738 3319 95 140 = true := by decide +kernel
theorem cert3_2_100 : byModulus 128 541 1491 35466 3323 95 100 = true := by decide +kernel
theorem cert3_3_140 : byModulus 56 263 542 40438 3367 95 140 = true := by decide +kernel
theorem cert3_3_100 : byModulus 56 261 542 40098 3362 95 100 = true := by decide +kernel
end ShrincsGolfCandidate.Match.Num

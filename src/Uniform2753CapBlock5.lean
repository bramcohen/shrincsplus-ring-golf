import Uniform2753CapCheck
namespace ShrincsGolfCandidate.Match.Num
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option maxHeartbeats 4000000
theorem cert3_4_140 : byModulus 32 180 262 49312 3477 95 140 = true := by decide +kernel
theorem cert3_4_100 : byModulus 32 178 262 48701 3471 95 100 = true := by decide +kernel
theorem cert3_5_140 : byModulus 16 144 179 82083 3697 95 140 = true := by decide +kernel
theorem cert3_5_100 : byModulus 16 142 179 80828 3692 95 100 = true := by decide +kernel
theorem cert3_6_140 : byModulus 16 140 143 79563 3687 95 140 = true := by decide +kernel
theorem cert3_6_100 : byModulus 16 138 143 78375 3681 95 100 = true := by decide +kernel
end ShrincsGolfCandidate.Match.Num

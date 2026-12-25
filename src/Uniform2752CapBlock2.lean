import Uniform2752CapsHT1
import Uniform2752CapsHT2

/-! 2,752 version of `Uniform2753CapBlock2`: the same six-line block position, with each 2,753 tuple replaced by the
2,752 tuple of main (`Uniform2752CapsHT{0,1,2}` for the lower trees, `Uniform2752TopCaps` for HT3).  Lower-tree
statements are restated and closed by the main theorem `certHT*` (no second kernel run); HT3 statements are checked
by `decide +kernel` as in `Uniform2752TopCaps`. -/
namespace ShrincsGolfCandidate.Match.Num.Cap2752
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option maxHeartbeats 4000000

theorem cert2752_1_4_46 : byModulus 131 344 626 18775 3180 95 46 = true := certHT1_4
theorem cert2752_1_5_46 : byModulus 32 140 343 37394 3319 95 46 = true := certHT1_5
theorem cert2752_1_6_46 : byModulus 17 81 139 41096 3376 95 46 = true := certHT1_6
theorem cert2752_1_7_46 : byModulus 16 69 80 36802 3309 95 46 = true := certHT1_7
theorem cert2752_2_0_52 : byModulus 90 10988 1328198 962171 4074 510 52 = true := certHT2_0
theorem cert2752_2_1_52 : byModulus 512 2482 10987 28464 3790 95 52 = true := certHT2_1

#print axioms cert2752_1_4_46
#print axioms cert2752_1_5_46
#print axioms cert2752_1_6_46
#print axioms cert2752_1_7_46
#print axioms cert2752_2_0_52
#print axioms cert2752_2_1_52
end ShrincsGolfCandidate.Match.Num.Cap2752

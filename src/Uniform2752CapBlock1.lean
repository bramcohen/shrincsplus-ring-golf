import Uniform2752CapsHT0
import Uniform2752CapsHT1

/-! 2,752 version of `Uniform2753CapBlock1`: the same six-line block position, with each 2,753 tuple replaced by the
2,752 tuple of main (`Uniform2752CapsHT{0,1,2}` for the lower trees, `Uniform2752TopCaps` for HT3).  Lower-tree
statements are restated and closed by the main theorem `certHT*` (no second kernel run); HT3 statements are checked
by `decide +kernel` as in `Uniform2752TopCaps`. -/
namespace ShrincsGolfCandidate.Match.Num.Cap2752
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option maxHeartbeats 4000000

theorem cert2752_0_6_41 : byModulus 16 74 128 39757 3357 95 41 = true := certHT0_6
theorem cert2752_0_7_41 : byModulus 16 64 73 33866 3254 95 41 = true := certHT0_7
theorem cert2752_1_0_46 : byModulus 78 9270 1090040 947378 4073 503 46 = true := certHT1_0
theorem cert2752_1_1_46 : byModulus 512 2283 9269 25799 3777 95 46 = true := certHT1_1
theorem cert2752_1_2_46 : byModulus 512 1185 2282 13299 3491 95 46 = true := certHT1_2
theorem cert2752_1_3_46 : byModulus 256 627 1184 15662 3333 95 46 = true := certHT1_3

#print axioms cert2752_0_6_41
#print axioms cert2752_0_7_41
#print axioms cert2752_1_0_46
#print axioms cert2752_1_1_46
#print axioms cert2752_1_2_46
#print axioms cert2752_1_3_46
end ShrincsGolfCandidate.Match.Num.Cap2752

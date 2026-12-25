import Uniform2752CapSound

/-! 2,752 version of `Uniform2753CapBlock4`: the same six-line block position, with each 2,753 tuple replaced by the
2,752 tuple of main (`Uniform2752CapsHT{0,1,2}` for the lower trees, `Uniform2752TopCaps` for HT3).  Lower-tree
statements are restated and closed by the main theorem `certHT*` (no second kernel run); HT3 statements are checked
by `decide +kernel` as in `Uniform2752TopCaps`. -/
namespace ShrincsGolfCandidate.Match.Num.Cap2752
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option maxHeartbeats 4000000

theorem cert2752_3_1_140 : byModulus 256 1492 7182 44598 3640 55 140 = true := by decide +kernel
theorem cert2752_3_1_100 : byModulus 256 1490 7182 44364 3643 55 100 = true := by decide +kernel
theorem cert2752_3_2_140 : byModulus 128 543 1491 35782 3317 55 140 = true := by decide +kernel
theorem cert2752_3_2_100 : byModulus 128 541 1491 35516 3321 55 100 = true := by decide +kernel
theorem cert2752_3_3_140 : byModulus 56 263 542 43242 3168 55 140 = true := by decide +kernel
theorem cert2752_3_3_100 : byModulus 56 261 542 42833 3170 55 100 = true := by decide +kernel

#print axioms cert2752_3_1_140
#print axioms cert2752_3_1_100
#print axioms cert2752_3_2_140
#print axioms cert2752_3_2_100
#print axioms cert2752_3_3_140
#print axioms cert2752_3_3_100
end ShrincsGolfCandidate.Match.Num.Cap2752

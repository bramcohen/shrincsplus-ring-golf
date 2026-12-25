import Uniform2752CapsHT0

/-! 2,752 version of `Uniform2753CapBlock0`: the same six-line block position, with each 2,753 tuple replaced by the
2,752 tuple of main (`Uniform2752CapsHT{0,1,2}` for the lower trees, `Uniform2752TopCaps` for HT3).  Lower-tree
statements are restated and closed by the main theorem `certHT*` (no second kernel run); HT3 statements are checked
by `decide +kernel` as in `Uniform2752TopCaps`. -/
namespace ShrincsGolfCandidate.Match.Num.Cap2752
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option maxHeartbeats 4000000

theorem cert2752_0_0_41 : byModulus 124 10611 898519 628484 4068 347 41 = true := certHT0_0
theorem cert2752_0_1_41 : byModulus 512 2430 10610 27070 3809 95 41 = true := certHT0_1
theorem cert2752_0_2_41 : byModulus 512 1214 2429 13448 3529 95 41 = true := certHT0_2
theorem cert2752_0_3_41 : byModulus 128 448 1213 24838 3429 95 41 = true := certHT0_3
theorem cert2752_0_4_41 : byModulus 128 293 447 16104 3074 95 41 = true := certHT0_4
theorem cert2752_0_5_41 : byModulus 32 129 292 34157 3260 95 41 = true := certHT0_5

#print axioms cert2752_0_0_41
#print axioms cert2752_0_1_41
#print axioms cert2752_0_2_41
#print axioms cert2752_0_3_41
#print axioms cert2752_0_4_41
#print axioms cert2752_0_5_41
end ShrincsGolfCandidate.Match.Num.Cap2752

import Uniform2752CapsHT2

/-! 2,752 version of `Uniform2753CapBlock3`: the same six-line block position, with each 2,753 tuple replaced by the
2,752 tuple of main (`Uniform2752CapsHT{0,1,2}` for the lower trees, `Uniform2752TopCaps` for HT3).  Lower-tree
statements are restated and closed by the main theorem `certHT*` (no second kernel run); HT3 statements are checked
by `decide +kernel` as in `Uniform2752TopCaps`. -/
namespace ShrincsGolfCandidate.Match.Num.Cap2752
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option maxHeartbeats 4000000

theorem cert2752_2_2_52 : byModulus 512 1237 2481 14102 3489 95 52 = true := certHT2_2
theorem cert2752_2_3_52 : byModulus 128 458 1236 26211 3400 95 52 = true := certHT2_3
theorem cert2752_2_4_52 : byModulus 120 293 457 17940 3044 95 52 = true := certHT2_4
theorem cert2752_2_5_52 : byModulus 32 135 292 35925 3293 95 52 = true := certHT2_5
theorem cert2752_2_6_52 : byModulus 32 105 134 27161 3094 95 52 = true := certHT2_6
theorem cert2752_2_7_52 : byModulus 8 64 104 72231 3651 95 52 = true := certHT2_7

#print axioms cert2752_2_2_52
#print axioms cert2752_2_3_52
#print axioms cert2752_2_4_52
#print axioms cert2752_2_5_52
#print axioms cert2752_2_6_52
#print axioms cert2752_2_7_52
end ShrincsGolfCandidate.Match.Num.Cap2752

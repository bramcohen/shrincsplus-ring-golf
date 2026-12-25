import Uniform2752CapSound

/-! 2,752 version of `Uniform2753CapBlock5`: the same six-line block position, with each 2,753 tuple replaced by the
2,752 tuple of main (`Uniform2752CapsHT{0,1,2}` for the lower trees, `Uniform2752TopCaps` for HT3).  Lower-tree
statements are restated and closed by the main theorem `certHT*` (no second kernel run); HT3 statements are checked
by `decide +kernel` as in `Uniform2752TopCaps`. -/
namespace ShrincsGolfCandidate.Match.Num.Cap2752
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000
set_option maxHeartbeats 4000000

theorem cert2752_3_4_140 : byModulus 32 180 262 52496 3109 55 140 = true := by decide +kernel
theorem cert2752_3_4_100 : byModulus 32 178 262 51925 3108 55 100 = true := by decide +kernel
theorem cert2752_3_5_140 : byModulus 16 144 179 82052 3312 55 140 = true := by decide +kernel
theorem cert2752_3_5_100 : byModulus 16 142 179 81045 3308 55 100 = true := by decide +kernel
theorem cert2752_3_6_140 : byModulus 16 140 143 78995 3257 55 140 = true := by decide +kernel
theorem cert2752_3_6_100 : byModulus 16 138 143 77992 3252 55 100 = true := by decide +kernel

#print axioms cert2752_3_4_140
#print axioms cert2752_3_4_100
#print axioms cert2752_3_5_140
#print axioms cert2752_3_5_100
#print axioms cert2752_3_6_140
#print axioms cert2752_3_6_100
end ShrincsGolfCandidate.Match.Num.Cap2752

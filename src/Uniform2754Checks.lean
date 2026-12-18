import Alias29PortNumbers

/-! Exact integer checks for Uniform2754. Separate the large powers from Mathlib.
The third argument of check is the target minus one. -/
namespace Uniform2754.Shortage
open ShrincsGolfCandidate.Match.Num
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

theorem rootCheck : check 7 9667 722180 537385 4066 262 36 = true := by decide +kernel
theorem firstCheck : check 9 2319 9666 25477 3808 14 36 = true := by decide +kernel
theorem secondCheck : check 9 1183 2318 12913 3541 10 36 = true := by decide +kernel
theorem thirdCheck : check 4 162 1182 93050 3740 45 36 = true := by decide +kernel
theorem fourthCheck : check 4 77 161 41538 3383 20 37 = true := by decide +kernel
theorem owner16Check : check 8 616 1182 14733 3400 11 34 = true := by decide +kernel
theorem owner32Check : check 8 274 161 6571 2481 7 39 = true := by decide +kernel
theorem owner64Check : check 8 211 76 5012 2027 7 39 = true := by decide +kernel

end Uniform2754.Shortage

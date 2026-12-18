import Alias29ContactsPairRankLite

namespace Uniform2754Radius
set_option maxHeartbeats 100000000
set_option maxRecDepth 31000
set_option exponentiation.threshold 300000
open Alias29.PairLite

def bits (s : Nat) : Mask := fun i => s.testBit i.val
def rootCalc (s j : Nat) := calcSum 0 8 1 (fun _ => 0) true j (fun _ => false) (bits s)

theorem raw1 : rootCalc 1 0 = 11936256 ∧ rootCalc 1 1 = 17250032 := by decide +kernel
theorem raw2 : rootCalc 2 0 = 11941632 ∧ rootCalc 2 1 = 17262032 := by decide +kernel
theorem raw3 : rootCalc 3 0 = 7763712 ∧ rootCalc 3 1 = 14437760 := by decide +kernel
theorem raw4 : rootCalc 4 0 = 12011328 ∧ rootCalc 4 1 = 17349600 := by decide +kernel
theorem raw5 : rootCalc 5 0 = 7699808 ∧ rootCalc 5 1 = 14315776 := by decide +kernel
theorem raw6 : rootCalc 6 0 = 7694688 ∧ rootCalc 6 1 = 14310080 := by decide +kernel
theorem raw7 : rootCalc 7 0 = 1066544 ∧ rootCalc 7 1 = 2133088 := by decide +kernel
theorem raw8 : rootCalc 8 0 = 35014720 ∧ rootCalc 8 1 = 40301232 := by decide +kernel
theorem raw9 : rootCalc 9 0 = 39272128 ∧ rootCalc 9 1 = 45894608 := by decide +kernel
theorem raw10 : rootCalc 10 0 = 39272640 ∧ rootCalc 10 1 = 45893872 := by decide +kernel
theorem raw11 : rootCalc 11 0 = 17660512 ∧ rootCalc 11 1 = 18750176 := by decide +kernel
theorem raw12 : rootCalc 12 0 = 148574720 ∧ rootCalc 12 1 = 155247776 := by decide +kernel
theorem raw13 : rootCalc 13 0 = 113865280 ∧ rootCalc 13 1 = 114949120 := by decide +kernel
theorem raw14 : rootCalc 14 0 = 524880000 ∧ rootCalc 14 1 = 525959296 := by decide +kernel
theorem raw15 : rootCalc 15 0 = 0 ∧ rootCalc 15 1 = 0 := by decide +kernel

#print axioms raw12
end Uniform2754Radius

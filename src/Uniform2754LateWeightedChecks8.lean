import Uniform2754LateWeightedTests
import Uniform2754LateWeightedCosts8

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

theorem checkedDate32 : fullTest costs8_0 costs8_4 32 = true := by decide +kernel
theorem checkedDate33 : fullTest costs8_1 costs8_4 33 = true := by decide +kernel
theorem checkedDate34 : fullTest costs8_2 costs8_4 34 = true := by decide +kernel

private theorem part0 : part costs8_3 costs8_4 35 ((walks 8 1).getD 0 {}) = true := by decide +kernel
private theorem part1 : part costs8_3 costs8_4 35 ((walks 8 1).getD 1 {}) = true := by decide +kernel
private theorem part2 : part costs8_3 costs8_4 35 ((walks 8 1).getD 2 {}) = true := by decide +kernel
private theorem part3 : part costs8_3 costs8_4 35 ((walks 8 1).getD 3 {}) = true := by decide +kernel
private theorem part4 : part costs8_3 costs8_4 35 ((walks 8 1).getD 4 {}) = true := by decide +kernel
private theorem part5 : part costs8_3 costs8_4 35 ((walks 8 1).getD 5 {}) = true := by decide +kernel
private theorem part6 : part costs8_3 costs8_4 35 ((walks 8 1).getD 6 {}) = true := by decide +kernel
private theorem part7 : part costs8_3 costs8_4 35 ((walks 8 1).getD 7 {}) = true := by decide +kernel
private theorem part8 : part costs8_3 costs8_4 35 ((walks 8 1).getD 8 {}) = true := by decide +kernel
private theorem part9 : part costs8_3 costs8_4 35 ((walks 8 1).getD 9 {}) = true := by decide +kernel

theorem checkedDate35 : fullTest costs8_3 costs8_4 35 = true := by
  change ((walks 8 1).all (part costs8_3 costs8_4 35)) = true
  have eq : walks 8 1 = [(walks 8 1).getD 0 {},
      (walks 8 1).getD 1 {},
      (walks 8 1).getD 2 {},
      (walks 8 1).getD 3 {},
      (walks 8 1).getD 4 {},
      (walks 8 1).getD 5 {},
      (walks 8 1).getD 6 {},
      (walks 8 1).getD 7 {},
      (walks 8 1).getD 8 {},
      (walks 8 1).getD 9 {}] := by decide +kernel
  rw [eq]
  simp only [List.all_cons,List.all_nil,part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,Bool.and_self]

#print axioms checkedDate35
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

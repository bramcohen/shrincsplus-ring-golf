import Uniform2754LateWeightedTests
import Uniform2754LateWeightedCosts2

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

theorem checkedDate8 : fullTest costs2_0 costs2_4 8 = true := by decide +kernel
theorem checkedDate9 : fullTest costs2_1 costs2_4 9 = true := by decide +kernel
theorem checkedDate10 : fullTest costs2_2 costs2_4 10 = true := by decide +kernel

private theorem part0 : part costs2_3 costs2_4 11 ((walks 2 1).getD 0 {}) = true := by decide +kernel
private theorem part1 : part costs2_3 costs2_4 11 ((walks 2 1).getD 1 {}) = true := by decide +kernel
private theorem part2 : part costs2_3 costs2_4 11 ((walks 2 1).getD 2 {}) = true := by decide +kernel
private theorem part3 : part costs2_3 costs2_4 11 ((walks 2 1).getD 3 {}) = true := by decide +kernel
private theorem part4 : part costs2_3 costs2_4 11 ((walks 2 1).getD 4 {}) = true := by decide +kernel
private theorem part5 : part costs2_3 costs2_4 11 ((walks 2 1).getD 5 {}) = true := by decide +kernel
private theorem part6 : part costs2_3 costs2_4 11 ((walks 2 1).getD 6 {}) = true := by decide +kernel
private theorem part7 : part costs2_3 costs2_4 11 ((walks 2 1).getD 7 {}) = true := by decide +kernel
private theorem part8 : part costs2_3 costs2_4 11 ((walks 2 1).getD 8 {}) = true := by decide +kernel
private theorem part9 : part costs2_3 costs2_4 11 ((walks 2 1).getD 9 {}) = true := by decide +kernel

theorem checkedDate11 : fullTest costs2_3 costs2_4 11 = true := by
  change ((walks 2 1).all (part costs2_3 costs2_4 11)) = true
  have eq : walks 2 1 = [(walks 2 1).getD 0 {},
      (walks 2 1).getD 1 {},
      (walks 2 1).getD 2 {},
      (walks 2 1).getD 3 {},
      (walks 2 1).getD 4 {},
      (walks 2 1).getD 5 {},
      (walks 2 1).getD 6 {},
      (walks 2 1).getD 7 {},
      (walks 2 1).getD 8 {},
      (walks 2 1).getD 9 {}] := by decide +kernel
  rw [eq]
  simp only [List.all_cons,List.all_nil,part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,Bool.and_self]

#print axioms checkedDate11
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

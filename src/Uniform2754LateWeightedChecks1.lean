import Uniform2754LateWeightedTests
import Uniform2754LateWeightedCosts1

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

theorem checkedDate4 : fullTest costs1_0 costs1_4 4 = true := by decide +kernel
theorem checkedDate5 : fullTest costs1_1 costs1_4 5 = true := by decide +kernel
theorem checkedDate6 : fullTest costs1_2 costs1_4 6 = true := by decide +kernel

private theorem part0 : part costs1_3 costs1_4 7 ((walks 1 1).getD 0 {}) = true := by decide +kernel
private theorem part1 : part costs1_3 costs1_4 7 ((walks 1 1).getD 1 {}) = true := by decide +kernel
private theorem part2 : part costs1_3 costs1_4 7 ((walks 1 1).getD 2 {}) = true := by decide +kernel
private theorem part3 : part costs1_3 costs1_4 7 ((walks 1 1).getD 3 {}) = true := by decide +kernel
private theorem part4 : part costs1_3 costs1_4 7 ((walks 1 1).getD 4 {}) = true := by decide +kernel
private theorem part5 : part costs1_3 costs1_4 7 ((walks 1 1).getD 5 {}) = true := by decide +kernel
private theorem part6 : part costs1_3 costs1_4 7 ((walks 1 1).getD 6 {}) = true := by decide +kernel
private theorem part7 : part costs1_3 costs1_4 7 ((walks 1 1).getD 7 {}) = true := by decide +kernel
private theorem part8 : part costs1_3 costs1_4 7 ((walks 1 1).getD 8 {}) = true := by decide +kernel
private theorem part9 : part costs1_3 costs1_4 7 ((walks 1 1).getD 9 {}) = true := by decide +kernel

theorem checkedDate7 : fullTest costs1_3 costs1_4 7 = true := by
  change ((walks 1 1).all (part costs1_3 costs1_4 7)) = true
  have eq : walks 1 1 = [(walks 1 1).getD 0 {},
      (walks 1 1).getD 1 {},
      (walks 1 1).getD 2 {},
      (walks 1 1).getD 3 {},
      (walks 1 1).getD 4 {},
      (walks 1 1).getD 5 {},
      (walks 1 1).getD 6 {},
      (walks 1 1).getD 7 {},
      (walks 1 1).getD 8 {},
      (walks 1 1).getD 9 {}] := by decide +kernel
  rw [eq]
  simp only [List.all_cons,List.all_nil,part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,Bool.and_self]

#print axioms checkedDate7
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

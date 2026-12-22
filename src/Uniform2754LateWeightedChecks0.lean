import Uniform2754LateWeightedTests
import Uniform2754LateWeightedCosts0

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

theorem checkedDate0 : fullTest costs0_0 costs0_4 0 = true := by decide +kernel
theorem checkedDate1 : fullTest costs0_1 costs0_4 1 = true := by decide +kernel
theorem checkedDate2 : fullTest costs0_2 costs0_4 2 = true := by decide +kernel

private theorem part0 : part costs0_3 costs0_4 3 ((walks 0 1).getD 0 {}) = true := by decide +kernel
private theorem part1 : part costs0_3 costs0_4 3 ((walks 0 1).getD 1 {}) = true := by decide +kernel
private theorem part2 : part costs0_3 costs0_4 3 ((walks 0 1).getD 2 {}) = true := by decide +kernel
private theorem part3 : part costs0_3 costs0_4 3 ((walks 0 1).getD 3 {}) = true := by decide +kernel
private theorem part4 : part costs0_3 costs0_4 3 ((walks 0 1).getD 4 {}) = true := by decide +kernel
private theorem part5 : part costs0_3 costs0_4 3 ((walks 0 1).getD 5 {}) = true := by decide +kernel
private theorem part6 : part costs0_3 costs0_4 3 ((walks 0 1).getD 6 {}) = true := by decide +kernel
private theorem part7 : part costs0_3 costs0_4 3 ((walks 0 1).getD 7 {}) = true := by decide +kernel
private theorem part8 : part costs0_3 costs0_4 3 ((walks 0 1).getD 8 {}) = true := by decide +kernel
private theorem part9 : part costs0_3 costs0_4 3 ((walks 0 1).getD 9 {}) = true := by decide +kernel

theorem checkedDate3 : fullTest costs0_3 costs0_4 3 = true := by
  change ((walks 0 1).all (part costs0_3 costs0_4 3)) = true
  have eq : walks 0 1 = [(walks 0 1).getD 0 {},
      (walks 0 1).getD 1 {},
      (walks 0 1).getD 2 {},
      (walks 0 1).getD 3 {},
      (walks 0 1).getD 4 {},
      (walks 0 1).getD 5 {},
      (walks 0 1).getD 6 {},
      (walks 0 1).getD 7 {},
      (walks 0 1).getD 8 {},
      (walks 0 1).getD 9 {}] := by decide +kernel
  rw [eq]
  simp only [List.all_cons,List.all_nil,part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,Bool.and_self]

#print axioms checkedDate3
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

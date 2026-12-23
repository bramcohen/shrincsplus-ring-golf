import Uniform2754ChainLateProofH10Rows0
import Uniform2754ChainLateProofH10Rows768
import Uniform2754ChainLateProofH10Rows1536
import Uniform2754ChainLateProofH10Rows2304

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.H10

theorem checked : ∀ i : Fin 3051, check 10 table i.val = true := by
  intro i
  by_cases h : i.val < 768
  · simpa only [Nat.zero_add] using row0 ⟨i.val, h⟩
  by_cases j : i.val < 1536
  · simpa only [Nat.add_sub_of_le (show 768 ≤ i.val by omega)] using
      row768 ⟨i.val - 768, by omega⟩
  by_cases k : i.val < 2304
  · simpa only [Nat.add_sub_of_le (show 1536 ≤ i.val by omega)] using
      row1536 ⟨i.val - 1536, by omega⟩
  simpa only [Nat.add_sub_of_le (show 2304 ≤ i.val by omega)] using
    row2304 ⟨i.val - 2304, by omega⟩

#print axioms checked
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.H10

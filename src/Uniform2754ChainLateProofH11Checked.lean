import Uniform2754ChainLateProofH11Rows0
import Uniform2754ChainLateProofH11Rows768
import Uniform2754ChainLateProofH11Rows1536
import Uniform2754ChainLateProofH11Rows2304
import Uniform2754ChainLateProofH11Rows3072
import Uniform2754ChainLateProofH11Rows3840
import Uniform2754ChainLateProofH11Rows4608
import Uniform2754ChainLateProofH11Rows4992
import Uniform2754ChainLateProofH11Rows5376
import Uniform2754ChainLateProofH11Rows5760
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.H11
set_option maxRecDepth 24000
theorem checked : ∀ i : Fin 6121, check 11 table i.val = true := by
  intro i
  by_cases e0 : i.val < 768
  · have a := row0 ⟨i.val-0,by omega⟩
    simpa only [Nat.add_sub_of_le (show 0 ≤ i.val by omega)] using a
  by_cases e768 : i.val < 1536
  · have a := row768 ⟨i.val-768,by omega⟩
    simpa only [Nat.add_sub_of_le (show 768 ≤ i.val by omega)] using a
  by_cases e1536 : i.val < 2304
  · have a := row1536 ⟨i.val-1536,by omega⟩
    simpa only [Nat.add_sub_of_le (show 1536 ≤ i.val by omega)] using a
  by_cases e2304 : i.val < 3072
  · have a := row2304 ⟨i.val-2304,by omega⟩
    simpa only [Nat.add_sub_of_le (show 2304 ≤ i.val by omega)] using a
  by_cases e3072 : i.val < 3840
  · have a := row3072 ⟨i.val-3072,by omega⟩
    simpa only [Nat.add_sub_of_le (show 3072 ≤ i.val by omega)] using a
  by_cases e3840 : i.val < 4608
  · have a := row3840 ⟨i.val-3840,by omega⟩
    simpa only [Nat.add_sub_of_le (show 3840 ≤ i.val by omega)] using a
  by_cases e4608 : i.val < 4992
  · have a := row4608 ⟨i.val-4608,by omega⟩
    simpa only [Nat.add_sub_of_le (show 4608 ≤ i.val by omega)] using a
  by_cases e4992 : i.val < 5376
  · have a := row4992 ⟨i.val-4992,by omega⟩
    simpa only [Nat.add_sub_of_le (show 4992 ≤ i.val by omega)] using a
  by_cases e5376 : i.val < 5760
  · have a := row5376 ⟨i.val-5376,by omega⟩
    simpa only [Nat.add_sub_of_le (show 5376 ≤ i.val by omega)] using a
  by_cases e5760 : i.val < 6121
  · have a := row5760 ⟨i.val-5760,by omega⟩
    simpa only [Nat.add_sub_of_le (show 5760 ≤ i.val by omega)] using a
  omega
#print axioms checked
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.H11

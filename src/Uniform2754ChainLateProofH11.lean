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
theorem result : packed 11 (-1) 0 31 = 0xc7b478edc97e00000000000000004086cee41a6a000000000000000014c9239e1a0c000000000000000006aca7afdf6000000000000000000222db64e098000000000000000000ae6be5f3a6000000000000000000376e96eaea000000000000000000118c87c786000000000000000000058877fecc00000000000000000001bc8f137e000000000000000000008ace34cc000000000000000000002b225272000000000000000000000d57415600000000000000000000041c3bbd000000000000000000000142b096000000000000000000000062a74400000000000000000000001de38600000000000000000000000910bc000000000000000000000002b134000000000000000000000000b9dc00000000000000000000000032840000000000000000000000000e0900000000000000000000000003ea00000000000000000000000001240000000000000000000000000054000000000000000000000000001b00000000000000000000000000080000000000000000000000000003000000000000000000000000000100000000000000000000000000000000000000000000000000000000 := by
  exact (sound (by decide) checked 6120 (by decide)).symm
#print axioms result
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.H11

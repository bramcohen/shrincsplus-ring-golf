import Uniform2754HighSourceOrderedEventSpecialChkWq10
import Uniform2754HighSourceOrderedEventSpecialChkWq11
import Uniform2754HighSourceOrderedEventSpecialChkWq12
import Uniform2754HighSourceOrderedEventSpecialChkWq13
import Uniform2754HighSourceOrderedEventSpecialChkWq14
import Uniform2754HighSourceOrderedEventSpecialChkWq15
import Uniform2754HighSourceOrderedEventSpecialChkWq16
import Uniform2754HighSourceOrderedEventSpecialChkWq17
import Uniform2754HighSourceOrderedEventSpecialChkWq18
import Uniform2754HighSourceOrderedEventSpecialChkWq19
import Uniform2754HighSourceOrderedEventSpecialGlue
import Uniform2754HighSourceOrderedEventSpecialAsmWq29
/-!
`TabOK` for the shared table Wq1 from the 46 per-date checks (amine).  DRAFT, UNTESTED (not built).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem tabOK_Wq1 :
    TabOK (2 ^ 32) tabWq1 aFWq1 bFWq1 ppFWq1 GFWq1 := by
  refine tabOK_of_dateOK (2 ^ 32) tabWq1 aFWq1 bFWq1 ppFWq1 GFWq1 (by norm_num) ?_
    (fun t => le_max_left _ _) ?_
  · intro t ht
    interval_cases t
    · exact dWq1_0
    · exact dWq1_1
    · exact dWq1_2
    · exact dWq1_3
    · exact dWq1_4
    · exact dWq1_5
    · exact dWq1_6
    · exact dWq1_7
    · exact dWq1_8
    · exact dWq1_9
    · exact dWq1_10
    · exact dWq1_11
    · exact dWq1_12
    · exact dWq1_13
    · exact dWq1_14
    · exact dWq1_15
    · exact dWq1_16
    · exact dWq1_17
    · exact dWq1_18
    · exact dWq1_19
    · exact dWq1_20
    · exact dWq1_21
    · exact dWq1_22
    · exact dWq1_23
    · exact dWq1_24
    · exact dWq1_25
    · exact dWq1_26
    · exact dWq1_27
    · exact dWq1_28
    · exact dWq1_29
    · exact dWq1_30
    · exact dWq1_31
    · exact dWq1_32
    · exact dWq1_33
    · exact dWq1_34
    · exact dWq1_35
    · exact dWq1_36
    · exact dWq1_37
    · exact dWq1_38
    · exact dWq1_39
    · exact dWq1_40
    · exact dWq1_41
    · exact dWq1_42
    · exact dWq1_43
    · exact dWq1_44
    · exact dWq1_45
  · intro t ht d e
    have h0 : (rowsWq1).getD t 0 = 0 := by
      rcases Nat.lt_or_ge t 47 with h | h
      · have : t = 46 := by omega
        subst this
        decide +kernel
      · exact List.getD_eq_default _ _ (by
          have : (rowsWq1).length = 47 := by decide +kernel
          omega)
    unfold tabWq1 rowFnP
    rw [h0]
    exact pget_zero _ _

#print axioms tabOK_Wq1
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

import Uniform2754HighSourceOrderedEventSpecialChkFq10
import Uniform2754HighSourceOrderedEventSpecialChkFq11
import Uniform2754HighSourceOrderedEventSpecialChkFq12
import Uniform2754HighSourceOrderedEventSpecialChkFq13
import Uniform2754HighSourceOrderedEventSpecialChkFq14
import Uniform2754HighSourceOrderedEventSpecialChkFq15
import Uniform2754HighSourceOrderedEventSpecialChkFq16
import Uniform2754HighSourceOrderedEventSpecialChkFq17
import Uniform2754HighSourceOrderedEventSpecialChkFq18
import Uniform2754HighSourceOrderedEventSpecialChkFq19
import Uniform2754HighSourceOrderedEventSpecialGlue
import Uniform2754HighSourceOrderedEventSpecialAsmWq29
/-!
`TabOK` for the shared table Fq1 from the 46 per-date checks (amine).  DRAFT, UNTESTED (not built).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem tabOK_Fq1 :
    TabOK (2 ^ 32) tabFq1 aFFq1 bFFq1 ppFFq1 GFFq1 := by
  refine tabOK_of_dateOK (2 ^ 32) tabFq1 aFFq1 bFFq1 ppFFq1 GFFq1 (by norm_num) ?_
    (fun t => le_max_left _ _) ?_
  · intro t ht
    interval_cases t
    · exact dFq1_0
    · exact dFq1_1
    · exact dFq1_2
    · exact dFq1_3
    · exact dFq1_4
    · exact dFq1_5
    · exact dFq1_6
    · exact dFq1_7
    · exact dFq1_8
    · exact dFq1_9
    · exact dFq1_10
    · exact dFq1_11
    · exact dFq1_12
    · exact dFq1_13
    · exact dFq1_14
    · exact dFq1_15
    · exact dFq1_16
    · exact dFq1_17
    · exact dFq1_18
    · exact dFq1_19
    · exact dFq1_20
    · exact dFq1_21
    · exact dFq1_22
    · exact dFq1_23
    · exact dFq1_24
    · exact dFq1_25
    · exact dFq1_26
    · exact dFq1_27
    · exact dFq1_28
    · exact dFq1_29
    · exact dFq1_30
    · exact dFq1_31
    · exact dFq1_32
    · exact dFq1_33
    · exact dFq1_34
    · exact dFq1_35
    · exact dFq1_36
    · exact dFq1_37
    · exact dFq1_38
    · exact dFq1_39
    · exact dFq1_40
    · exact dFq1_41
    · exact dFq1_42
    · exact dFq1_43
    · exact dFq1_44
    · exact dFq1_45
  · intro t ht d e
    have h0 : (rowsFq1).getD t 0 = 0 := by
      rcases Nat.lt_or_ge t 47 with h | h
      · have : t = 46 := by omega
        subst this
        decide +kernel
      · exact List.getD_eq_default _ _ (by
          have : (rowsFq1).length = 47 := by decide +kernel
          omega)
    unfold tabFq1 rowFnP
    rw [h0]
    exact pget_zero _ _

#print axioms tabOK_Fq1
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

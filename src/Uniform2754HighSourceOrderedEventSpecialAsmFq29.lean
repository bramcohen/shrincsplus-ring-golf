import Uniform2754HighSourceOrderedEventSpecialChkFq290
import Uniform2754HighSourceOrderedEventSpecialChkFq291
import Uniform2754HighSourceOrderedEventSpecialChkFq292
import Uniform2754HighSourceOrderedEventSpecialChkFq293
import Uniform2754HighSourceOrderedEventSpecialChkFq294
import Uniform2754HighSourceOrderedEventSpecialChkFq295
import Uniform2754HighSourceOrderedEventSpecialChkFq296
import Uniform2754HighSourceOrderedEventSpecialChkFq297
import Uniform2754HighSourceOrderedEventSpecialChkFq298
import Uniform2754HighSourceOrderedEventSpecialChkFq299
import Uniform2754HighSourceOrderedEventSpecialGlue
import Uniform2754HighSourceOrderedEventSpecialAsmWq29
/-!
`TabOK` for the shared table Fq29 from the 46 per-date checks (amine).  DRAFT, UNTESTED (not built).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem tabOK_Fq29 :
    TabOK (2 ^ 32) tabFq29 aFFq29 bFFq29 ppFFq29 GFFq29 := by
  refine tabOK_of_dateOK (2 ^ 32) tabFq29 aFFq29 bFFq29 ppFFq29 GFFq29 (by norm_num) ?_
    (fun t => le_max_left _ _) ?_
  · intro t ht
    interval_cases t
    · exact dFq29_0
    · exact dFq29_1
    · exact dFq29_2
    · exact dFq29_3
    · exact dFq29_4
    · exact dFq29_5
    · exact dFq29_6
    · exact dFq29_7
    · exact dFq29_8
    · exact dFq29_9
    · exact dFq29_10
    · exact dFq29_11
    · exact dFq29_12
    · exact dFq29_13
    · exact dFq29_14
    · exact dFq29_15
    · exact dFq29_16
    · exact dFq29_17
    · exact dFq29_18
    · exact dFq29_19
    · exact dFq29_20
    · exact dFq29_21
    · exact dFq29_22
    · exact dFq29_23
    · exact dFq29_24
    · exact dFq29_25
    · exact dFq29_26
    · exact dFq29_27
    · exact dFq29_28
    · exact dFq29_29
    · exact dFq29_30
    · exact dFq29_31
    · exact dFq29_32
    · exact dFq29_33
    · exact dFq29_34
    · exact dFq29_35
    · exact dFq29_36
    · exact dFq29_37
    · exact dFq29_38
    · exact dFq29_39
    · exact dFq29_40
    · exact dFq29_41
    · exact dFq29_42
    · exact dFq29_43
    · exact dFq29_44
    · exact dFq29_45
  · intro t ht d e
    have h0 : (rowsFq29).getD t 0 = 0 := by
      rcases Nat.lt_or_ge t 47 with h | h
      · have : t = 46 := by omega
        subst this
        decide +kernel
      · exact List.getD_eq_default _ _ (by
          have : (rowsFq29).length = 47 := by decide +kernel
          omega)
    unfold tabFq29 rowFnP
    rw [h0]
    exact pget_zero _ _

#print axioms tabOK_Fq29
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

import Uniform2754HighSourceOrderedEventSpecialChkWq290
import Uniform2754HighSourceOrderedEventSpecialChkWq291
import Uniform2754HighSourceOrderedEventSpecialChkWq292
import Uniform2754HighSourceOrderedEventSpecialChkWq293
import Uniform2754HighSourceOrderedEventSpecialChkWq294
import Uniform2754HighSourceOrderedEventSpecialChkWq295
import Uniform2754HighSourceOrderedEventSpecialChkWq296
import Uniform2754HighSourceOrderedEventSpecialChkWq297
import Uniform2754HighSourceOrderedEventSpecialChkWq298
import Uniform2754HighSourceOrderedEventSpecialChkWq299
import Uniform2754HighSourceOrderedEventSpecialGlue
/-!
`TabOK` for the shared table Wq29 from the 46 per-date checks (amine).  DRAFT, UNTESTED (not built).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem pget_zero (W d : ℕ) : pget W 0 d = 0 := by
  simp [pget, decodeC]

theorem tabOK_Wq29 :
    TabOK (2 ^ 32) tabWq29 aFWq29 bFWq29 ppFWq29 GFWq29 := by
  refine tabOK_of_dateOK (2 ^ 32) tabWq29 aFWq29 bFWq29 ppFWq29 GFWq29 (by norm_num) ?_
    (fun t => le_max_left _ _) ?_
  · intro t ht
    interval_cases t
    · exact dWq29_0
    · exact dWq29_1
    · exact dWq29_2
    · exact dWq29_3
    · exact dWq29_4
    · exact dWq29_5
    · exact dWq29_6
    · exact dWq29_7
    · exact dWq29_8
    · exact dWq29_9
    · exact dWq29_10
    · exact dWq29_11
    · exact dWq29_12
    · exact dWq29_13
    · exact dWq29_14
    · exact dWq29_15
    · exact dWq29_16
    · exact dWq29_17
    · exact dWq29_18
    · exact dWq29_19
    · exact dWq29_20
    · exact dWq29_21
    · exact dWq29_22
    · exact dWq29_23
    · exact dWq29_24
    · exact dWq29_25
    · exact dWq29_26
    · exact dWq29_27
    · exact dWq29_28
    · exact dWq29_29
    · exact dWq29_30
    · exact dWq29_31
    · exact dWq29_32
    · exact dWq29_33
    · exact dWq29_34
    · exact dWq29_35
    · exact dWq29_36
    · exact dWq29_37
    · exact dWq29_38
    · exact dWq29_39
    · exact dWq29_40
    · exact dWq29_41
    · exact dWq29_42
    · exact dWq29_43
    · exact dWq29_44
    · exact dWq29_45
  · intro t ht d e
    have h0 : (rowsWq29).getD t 0 = 0 := by
      rcases Nat.lt_or_ge t 47 with h | h
      · have : t = 46 := by omega
        subst this
        decide +kernel
      · exact List.getD_eq_default _ _ (by
          have : (rowsWq29).length = 47 := by decide +kernel
          omega)
    unfold tabWq29 rowFnP
    rw [h0]
    exact pget_zero _ _

#print axioms tabOK_Wq29
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

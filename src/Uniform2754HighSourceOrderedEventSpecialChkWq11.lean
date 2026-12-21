import Uniform2754HighSourceOrderedEventSpecialDataWq1
import Uniform2754HighSourceOrderedEventSpecialChkFq11
/-!
Per-date checks of the shared table Wq1, dates 5..9 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq1_5 : dateOK (2 ^ 32) (ppFWq1 5) (aFWq1 5) (bFWq1 5) (GFWq1 5) 5
    (tabWq1 6) (tabWq1 5) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFWq1 5) ((widWq1).getD 6 0) ((rowsWq1).getD 6 0)
      ((widWq1).getD 5 0) ((rowsWq1).getD 5 0) (by decide +kernel))
    (by decide +kernel)

theorem dWq1_6 : dateOK (2 ^ 32) (ppFWq1 6) (aFWq1 6) (bFWq1 6) (GFWq1 6) 6
    (tabWq1 7) (tabWq1 6) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFWq1 6) ((widWq1).getD 7 0) ((rowsWq1).getD 7 0)
      ((widWq1).getD 6 0) ((rowsWq1).getD 6 0) (by decide +kernel))
    (by decide +kernel)

theorem dWq1_7 : dateOK (2 ^ 32) (ppFWq1 7) (aFWq1 7) (bFWq1 7) (GFWq1 7) 7
    (tabWq1 8) (tabWq1 7) := by
  have hw0 : (widWq1).getD 7 0 = (widFq1).getD 7 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 7 0 = (rowsFq1).getD 7 0 := by decide +kernel
  have hw1 : (widWq1).getD 8 0 = (widFq1).getD 8 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 8 0 = (rowsFq1).getD 8 0 := by decide +kernel
  have hp : ppFWq1 7 = ppFFq1 7 := by decide +kernel
  have ha : aFWq1 7 = aFFq1 7 := by decide +kernel
  have hb : bFWq1 7 = bFFq1 7 := by decide +kernel
  have hg : GFWq1 7 = GFFq1 7 := by decide +kernel
  have e0 : tabWq1 7 = tabFq1 7 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 8 = tabFq1 8 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_7

theorem dWq1_8 : dateOK (2 ^ 32) (ppFWq1 8) (aFWq1 8) (bFWq1 8) (GFWq1 8) 8
    (tabWq1 9) (tabWq1 8) := by
  have hw0 : (widWq1).getD 8 0 = (widFq1).getD 8 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 8 0 = (rowsFq1).getD 8 0 := by decide +kernel
  have hw1 : (widWq1).getD 9 0 = (widFq1).getD 9 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 9 0 = (rowsFq1).getD 9 0 := by decide +kernel
  have hp : ppFWq1 8 = ppFFq1 8 := by decide +kernel
  have ha : aFWq1 8 = aFFq1 8 := by decide +kernel
  have hb : bFWq1 8 = bFFq1 8 := by decide +kernel
  have hg : GFWq1 8 = GFFq1 8 := by decide +kernel
  have e0 : tabWq1 8 = tabFq1 8 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 9 = tabFq1 9 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_8

theorem dWq1_9 : dateOK (2 ^ 32) (ppFWq1 9) (aFWq1 9) (bFWq1 9) (GFWq1 9) 9
    (tabWq1 10) (tabWq1 9) := by
  have hw0 : (widWq1).getD 9 0 = (widFq1).getD 9 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 9 0 = (rowsFq1).getD 9 0 := by decide +kernel
  have hw1 : (widWq1).getD 10 0 = (widFq1).getD 10 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 10 0 = (rowsFq1).getD 10 0 := by decide +kernel
  have hp : ppFWq1 9 = ppFFq1 9 := by decide +kernel
  have ha : aFWq1 9 = aFFq1 9 := by decide +kernel
  have hb : bFWq1 9 = bFFq1 9 := by decide +kernel
  have hg : GFWq1 9 = GFFq1 9 := by decide +kernel
  have e0 : tabWq1 9 = tabFq1 9 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 10 = tabFq1 10 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_9

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

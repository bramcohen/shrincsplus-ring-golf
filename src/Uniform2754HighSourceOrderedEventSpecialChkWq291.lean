import Uniform2754HighSourceOrderedEventSpecialDataWq29
import Uniform2754HighSourceOrderedEventSpecialChkFq291
/-!
Per-date checks of the shared table Wq29, dates 5..9 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq29_5 : dateOK (2 ^ 32) (ppFWq29 5) (aFWq29 5) (bFWq29 5) (GFWq29 5) 5
    (tabWq29 6) (tabWq29 5) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFWq29 5) ((widWq29).getD 6 0) ((rowsWq29).getD 6 0)
      ((widWq29).getD 5 0) ((rowsWq29).getD 5 0) (by decide +kernel))
    (by decide +kernel)

theorem dWq29_6 : dateOK (2 ^ 32) (ppFWq29 6) (aFWq29 6) (bFWq29 6) (GFWq29 6) 6
    (tabWq29 7) (tabWq29 6) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFWq29 6) ((widWq29).getD 7 0) ((rowsWq29).getD 7 0)
      ((widWq29).getD 6 0) ((rowsWq29).getD 6 0) (by decide +kernel))
    (by decide +kernel)

theorem dWq29_7 : dateOK (2 ^ 32) (ppFWq29 7) (aFWq29 7) (bFWq29 7) (GFWq29 7) 7
    (tabWq29 8) (tabWq29 7) := by
  have hw0 : (widWq29).getD 7 0 = (widFq29).getD 7 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 7 0 = (rowsFq29).getD 7 0 := by decide +kernel
  have hw1 : (widWq29).getD 8 0 = (widFq29).getD 8 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 8 0 = (rowsFq29).getD 8 0 := by decide +kernel
  have hp : ppFWq29 7 = ppFFq29 7 := by decide +kernel
  have ha : aFWq29 7 = aFFq29 7 := by decide +kernel
  have hb : bFWq29 7 = bFFq29 7 := by decide +kernel
  have hg : GFWq29 7 = GFFq29 7 := by decide +kernel
  have e0 : tabWq29 7 = tabFq29 7 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 8 = tabFq29 8 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_7

theorem dWq29_8 : dateOK (2 ^ 32) (ppFWq29 8) (aFWq29 8) (bFWq29 8) (GFWq29 8) 8
    (tabWq29 9) (tabWq29 8) := by
  have hw0 : (widWq29).getD 8 0 = (widFq29).getD 8 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 8 0 = (rowsFq29).getD 8 0 := by decide +kernel
  have hw1 : (widWq29).getD 9 0 = (widFq29).getD 9 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 9 0 = (rowsFq29).getD 9 0 := by decide +kernel
  have hp : ppFWq29 8 = ppFFq29 8 := by decide +kernel
  have ha : aFWq29 8 = aFFq29 8 := by decide +kernel
  have hb : bFWq29 8 = bFFq29 8 := by decide +kernel
  have hg : GFWq29 8 = GFFq29 8 := by decide +kernel
  have e0 : tabWq29 8 = tabFq29 8 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 9 = tabFq29 9 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_8

theorem dWq29_9 : dateOK (2 ^ 32) (ppFWq29 9) (aFWq29 9) (bFWq29 9) (GFWq29 9) 9
    (tabWq29 10) (tabWq29 9) := by
  have hw0 : (widWq29).getD 9 0 = (widFq29).getD 9 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 9 0 = (rowsFq29).getD 9 0 := by decide +kernel
  have hw1 : (widWq29).getD 10 0 = (widFq29).getD 10 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 10 0 = (rowsFq29).getD 10 0 := by decide +kernel
  have hp : ppFWq29 9 = ppFFq29 9 := by decide +kernel
  have ha : aFWq29 9 = aFFq29 9 := by decide +kernel
  have hb : bFWq29 9 = bFFq29 9 := by decide +kernel
  have hg : GFWq29 9 = GFFq29 9 := by decide +kernel
  have e0 : tabWq29 9 = tabFq29 9 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 10 = tabFq29 10 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_9

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

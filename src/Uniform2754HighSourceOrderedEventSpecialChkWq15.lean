import Uniform2754HighSourceOrderedEventSpecialDataWq1
import Uniform2754HighSourceOrderedEventSpecialChkFq15
/-!
Per-date checks of the shared table Wq1, dates 25..29 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq1_25 : dateOK (2 ^ 32) (ppFWq1 25) (aFWq1 25) (bFWq1 25) (GFWq1 25) 25
    (tabWq1 26) (tabWq1 25) := by
  have hw0 : (widWq1).getD 25 0 = (widFq1).getD 25 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 25 0 = (rowsFq1).getD 25 0 := by decide +kernel
  have hw1 : (widWq1).getD 26 0 = (widFq1).getD 26 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 26 0 = (rowsFq1).getD 26 0 := by decide +kernel
  have hp : ppFWq1 25 = ppFFq1 25 := by decide +kernel
  have ha : aFWq1 25 = aFFq1 25 := by decide +kernel
  have hb : bFWq1 25 = bFFq1 25 := by decide +kernel
  have hg : GFWq1 25 = GFFq1 25 := by decide +kernel
  have e0 : tabWq1 25 = tabFq1 25 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 26 = tabFq1 26 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_25

theorem dWq1_26 : dateOK (2 ^ 32) (ppFWq1 26) (aFWq1 26) (bFWq1 26) (GFWq1 26) 26
    (tabWq1 27) (tabWq1 26) := by
  have hw0 : (widWq1).getD 26 0 = (widFq1).getD 26 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 26 0 = (rowsFq1).getD 26 0 := by decide +kernel
  have hw1 : (widWq1).getD 27 0 = (widFq1).getD 27 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 27 0 = (rowsFq1).getD 27 0 := by decide +kernel
  have hp : ppFWq1 26 = ppFFq1 26 := by decide +kernel
  have ha : aFWq1 26 = aFFq1 26 := by decide +kernel
  have hb : bFWq1 26 = bFFq1 26 := by decide +kernel
  have hg : GFWq1 26 = GFFq1 26 := by decide +kernel
  have e0 : tabWq1 26 = tabFq1 26 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 27 = tabFq1 27 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_26

theorem dWq1_27 : dateOK (2 ^ 32) (ppFWq1 27) (aFWq1 27) (bFWq1 27) (GFWq1 27) 27
    (tabWq1 28) (tabWq1 27) := by
  have hw0 : (widWq1).getD 27 0 = (widFq1).getD 27 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 27 0 = (rowsFq1).getD 27 0 := by decide +kernel
  have hw1 : (widWq1).getD 28 0 = (widFq1).getD 28 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 28 0 = (rowsFq1).getD 28 0 := by decide +kernel
  have hp : ppFWq1 27 = ppFFq1 27 := by decide +kernel
  have ha : aFWq1 27 = aFFq1 27 := by decide +kernel
  have hb : bFWq1 27 = bFFq1 27 := by decide +kernel
  have hg : GFWq1 27 = GFFq1 27 := by decide +kernel
  have e0 : tabWq1 27 = tabFq1 27 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 28 = tabFq1 28 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_27

theorem dWq1_28 : dateOK (2 ^ 32) (ppFWq1 28) (aFWq1 28) (bFWq1 28) (GFWq1 28) 28
    (tabWq1 29) (tabWq1 28) := by
  have hw0 : (widWq1).getD 28 0 = (widFq1).getD 28 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 28 0 = (rowsFq1).getD 28 0 := by decide +kernel
  have hw1 : (widWq1).getD 29 0 = (widFq1).getD 29 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 29 0 = (rowsFq1).getD 29 0 := by decide +kernel
  have hp : ppFWq1 28 = ppFFq1 28 := by decide +kernel
  have ha : aFWq1 28 = aFFq1 28 := by decide +kernel
  have hb : bFWq1 28 = bFFq1 28 := by decide +kernel
  have hg : GFWq1 28 = GFFq1 28 := by decide +kernel
  have e0 : tabWq1 28 = tabFq1 28 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 29 = tabFq1 29 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_28

theorem dWq1_29 : dateOK (2 ^ 32) (ppFWq1 29) (aFWq1 29) (bFWq1 29) (GFWq1 29) 29
    (tabWq1 30) (tabWq1 29) := by
  have hw0 : (widWq1).getD 29 0 = (widFq1).getD 29 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 29 0 = (rowsFq1).getD 29 0 := by decide +kernel
  have hw1 : (widWq1).getD 30 0 = (widFq1).getD 30 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 30 0 = (rowsFq1).getD 30 0 := by decide +kernel
  have hp : ppFWq1 29 = ppFFq1 29 := by decide +kernel
  have ha : aFWq1 29 = aFFq1 29 := by decide +kernel
  have hb : bFWq1 29 = bFFq1 29 := by decide +kernel
  have hg : GFWq1 29 = GFFq1 29 := by decide +kernel
  have e0 : tabWq1 29 = tabFq1 29 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 30 = tabFq1 30 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_29

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

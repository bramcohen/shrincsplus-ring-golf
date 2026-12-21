import Uniform2754HighSourceOrderedEventSpecialDataWq1
import Uniform2754HighSourceOrderedEventSpecialChkFq17
/-!
Per-date checks of the shared table Wq1, dates 35..39 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq1_35 : dateOK (2 ^ 32) (ppFWq1 35) (aFWq1 35) (bFWq1 35) (GFWq1 35) 35
    (tabWq1 36) (tabWq1 35) := by
  have hw0 : (widWq1).getD 35 0 = (widFq1).getD 35 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 35 0 = (rowsFq1).getD 35 0 := by decide +kernel
  have hw1 : (widWq1).getD 36 0 = (widFq1).getD 36 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 36 0 = (rowsFq1).getD 36 0 := by decide +kernel
  have hp : ppFWq1 35 = ppFFq1 35 := by decide +kernel
  have ha : aFWq1 35 = aFFq1 35 := by decide +kernel
  have hb : bFWq1 35 = bFFq1 35 := by decide +kernel
  have hg : GFWq1 35 = GFFq1 35 := by decide +kernel
  have e0 : tabWq1 35 = tabFq1 35 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 36 = tabFq1 36 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_35

theorem dWq1_36 : dateOK (2 ^ 32) (ppFWq1 36) (aFWq1 36) (bFWq1 36) (GFWq1 36) 36
    (tabWq1 37) (tabWq1 36) := by
  have hw0 : (widWq1).getD 36 0 = (widFq1).getD 36 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 36 0 = (rowsFq1).getD 36 0 := by decide +kernel
  have hw1 : (widWq1).getD 37 0 = (widFq1).getD 37 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 37 0 = (rowsFq1).getD 37 0 := by decide +kernel
  have hp : ppFWq1 36 = ppFFq1 36 := by decide +kernel
  have ha : aFWq1 36 = aFFq1 36 := by decide +kernel
  have hb : bFWq1 36 = bFFq1 36 := by decide +kernel
  have hg : GFWq1 36 = GFFq1 36 := by decide +kernel
  have e0 : tabWq1 36 = tabFq1 36 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 37 = tabFq1 37 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_36

theorem dWq1_37 : dateOK (2 ^ 32) (ppFWq1 37) (aFWq1 37) (bFWq1 37) (GFWq1 37) 37
    (tabWq1 38) (tabWq1 37) := by
  have hw0 : (widWq1).getD 37 0 = (widFq1).getD 37 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 37 0 = (rowsFq1).getD 37 0 := by decide +kernel
  have hw1 : (widWq1).getD 38 0 = (widFq1).getD 38 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 38 0 = (rowsFq1).getD 38 0 := by decide +kernel
  have hp : ppFWq1 37 = ppFFq1 37 := by decide +kernel
  have ha : aFWq1 37 = aFFq1 37 := by decide +kernel
  have hb : bFWq1 37 = bFFq1 37 := by decide +kernel
  have hg : GFWq1 37 = GFFq1 37 := by decide +kernel
  have e0 : tabWq1 37 = tabFq1 37 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 38 = tabFq1 38 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_37

theorem dWq1_38 : dateOK (2 ^ 32) (ppFWq1 38) (aFWq1 38) (bFWq1 38) (GFWq1 38) 38
    (tabWq1 39) (tabWq1 38) := by
  have hw0 : (widWq1).getD 38 0 = (widFq1).getD 38 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 38 0 = (rowsFq1).getD 38 0 := by decide +kernel
  have hw1 : (widWq1).getD 39 0 = (widFq1).getD 39 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 39 0 = (rowsFq1).getD 39 0 := by decide +kernel
  have hp : ppFWq1 38 = ppFFq1 38 := by decide +kernel
  have ha : aFWq1 38 = aFFq1 38 := by decide +kernel
  have hb : bFWq1 38 = bFFq1 38 := by decide +kernel
  have hg : GFWq1 38 = GFFq1 38 := by decide +kernel
  have e0 : tabWq1 38 = tabFq1 38 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 39 = tabFq1 39 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_38

theorem dWq1_39 : dateOK (2 ^ 32) (ppFWq1 39) (aFWq1 39) (bFWq1 39) (GFWq1 39) 39
    (tabWq1 40) (tabWq1 39) := by
  have hw0 : (widWq1).getD 39 0 = (widFq1).getD 39 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 39 0 = (rowsFq1).getD 39 0 := by decide +kernel
  have hw1 : (widWq1).getD 40 0 = (widFq1).getD 40 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 40 0 = (rowsFq1).getD 40 0 := by decide +kernel
  have hp : ppFWq1 39 = ppFFq1 39 := by decide +kernel
  have ha : aFWq1 39 = aFFq1 39 := by decide +kernel
  have hb : bFWq1 39 = bFFq1 39 := by decide +kernel
  have hg : GFWq1 39 = GFFq1 39 := by decide +kernel
  have e0 : tabWq1 39 = tabFq1 39 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 40 = tabFq1 40 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_39

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

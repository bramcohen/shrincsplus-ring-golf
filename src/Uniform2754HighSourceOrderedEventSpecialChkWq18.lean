import Uniform2754HighSourceOrderedEventSpecialDataWq1
import Uniform2754HighSourceOrderedEventSpecialChkFq18
/-!
Per-date checks of the shared table Wq1, dates 40..44 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq1_40 : dateOK (2 ^ 32) (ppFWq1 40) (aFWq1 40) (bFWq1 40) (GFWq1 40) 40
    (tabWq1 41) (tabWq1 40) := by
  have hw0 : (widWq1).getD 40 0 = (widFq1).getD 40 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 40 0 = (rowsFq1).getD 40 0 := by decide +kernel
  have hw1 : (widWq1).getD 41 0 = (widFq1).getD 41 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 41 0 = (rowsFq1).getD 41 0 := by decide +kernel
  have hp : ppFWq1 40 = ppFFq1 40 := by decide +kernel
  have ha : aFWq1 40 = aFFq1 40 := by decide +kernel
  have hb : bFWq1 40 = bFFq1 40 := by decide +kernel
  have hg : GFWq1 40 = GFFq1 40 := by decide +kernel
  have e0 : tabWq1 40 = tabFq1 40 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 41 = tabFq1 41 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_40

theorem dWq1_41 : dateOK (2 ^ 32) (ppFWq1 41) (aFWq1 41) (bFWq1 41) (GFWq1 41) 41
    (tabWq1 42) (tabWq1 41) := by
  have hw0 : (widWq1).getD 41 0 = (widFq1).getD 41 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 41 0 = (rowsFq1).getD 41 0 := by decide +kernel
  have hw1 : (widWq1).getD 42 0 = (widFq1).getD 42 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 42 0 = (rowsFq1).getD 42 0 := by decide +kernel
  have hp : ppFWq1 41 = ppFFq1 41 := by decide +kernel
  have ha : aFWq1 41 = aFFq1 41 := by decide +kernel
  have hb : bFWq1 41 = bFFq1 41 := by decide +kernel
  have hg : GFWq1 41 = GFFq1 41 := by decide +kernel
  have e0 : tabWq1 41 = tabFq1 41 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 42 = tabFq1 42 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_41

theorem dWq1_42 : dateOK (2 ^ 32) (ppFWq1 42) (aFWq1 42) (bFWq1 42) (GFWq1 42) 42
    (tabWq1 43) (tabWq1 42) := by
  have hw0 : (widWq1).getD 42 0 = (widFq1).getD 42 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 42 0 = (rowsFq1).getD 42 0 := by decide +kernel
  have hw1 : (widWq1).getD 43 0 = (widFq1).getD 43 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 43 0 = (rowsFq1).getD 43 0 := by decide +kernel
  have hp : ppFWq1 42 = ppFFq1 42 := by decide +kernel
  have ha : aFWq1 42 = aFFq1 42 := by decide +kernel
  have hb : bFWq1 42 = bFFq1 42 := by decide +kernel
  have hg : GFWq1 42 = GFFq1 42 := by decide +kernel
  have e0 : tabWq1 42 = tabFq1 42 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 43 = tabFq1 43 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_42

theorem dWq1_43 : dateOK (2 ^ 32) (ppFWq1 43) (aFWq1 43) (bFWq1 43) (GFWq1 43) 43
    (tabWq1 44) (tabWq1 43) := by
  have hw0 : (widWq1).getD 43 0 = (widFq1).getD 43 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 43 0 = (rowsFq1).getD 43 0 := by decide +kernel
  have hw1 : (widWq1).getD 44 0 = (widFq1).getD 44 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 44 0 = (rowsFq1).getD 44 0 := by decide +kernel
  have hp : ppFWq1 43 = ppFFq1 43 := by decide +kernel
  have ha : aFWq1 43 = aFFq1 43 := by decide +kernel
  have hb : bFWq1 43 = bFFq1 43 := by decide +kernel
  have hg : GFWq1 43 = GFFq1 43 := by decide +kernel
  have e0 : tabWq1 43 = tabFq1 43 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 44 = tabFq1 44 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_43

theorem dWq1_44 : dateOK (2 ^ 32) (ppFWq1 44) (aFWq1 44) (bFWq1 44) (GFWq1 44) 44
    (tabWq1 45) (tabWq1 44) := by
  have hw0 : (widWq1).getD 44 0 = (widFq1).getD 44 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 44 0 = (rowsFq1).getD 44 0 := by decide +kernel
  have hw1 : (widWq1).getD 45 0 = (widFq1).getD 45 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 45 0 = (rowsFq1).getD 45 0 := by decide +kernel
  have hp : ppFWq1 44 = ppFFq1 44 := by decide +kernel
  have ha : aFWq1 44 = aFFq1 44 := by decide +kernel
  have hb : bFWq1 44 = bFFq1 44 := by decide +kernel
  have hg : GFWq1 44 = GFFq1 44 := by decide +kernel
  have e0 : tabWq1 44 = tabFq1 44 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 45 = tabFq1 45 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_44

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

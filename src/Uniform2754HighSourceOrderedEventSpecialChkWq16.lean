import Uniform2754HighSourceOrderedEventSpecialDataWq1
import Uniform2754HighSourceOrderedEventSpecialChkFq16
/-!
Per-date checks of the shared table Wq1, dates 30..34 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq1_30 : dateOK (2 ^ 32) (ppFWq1 30) (aFWq1 30) (bFWq1 30) (GFWq1 30) 30
    (tabWq1 31) (tabWq1 30) := by
  have hw0 : (widWq1).getD 30 0 = (widFq1).getD 30 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 30 0 = (rowsFq1).getD 30 0 := by decide +kernel
  have hw1 : (widWq1).getD 31 0 = (widFq1).getD 31 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 31 0 = (rowsFq1).getD 31 0 := by decide +kernel
  have hp : ppFWq1 30 = ppFFq1 30 := by decide +kernel
  have ha : aFWq1 30 = aFFq1 30 := by decide +kernel
  have hb : bFWq1 30 = bFFq1 30 := by decide +kernel
  have hg : GFWq1 30 = GFFq1 30 := by decide +kernel
  have e0 : tabWq1 30 = tabFq1 30 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 31 = tabFq1 31 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_30

theorem dWq1_31 : dateOK (2 ^ 32) (ppFWq1 31) (aFWq1 31) (bFWq1 31) (GFWq1 31) 31
    (tabWq1 32) (tabWq1 31) := by
  have hw0 : (widWq1).getD 31 0 = (widFq1).getD 31 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 31 0 = (rowsFq1).getD 31 0 := by decide +kernel
  have hw1 : (widWq1).getD 32 0 = (widFq1).getD 32 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 32 0 = (rowsFq1).getD 32 0 := by decide +kernel
  have hp : ppFWq1 31 = ppFFq1 31 := by decide +kernel
  have ha : aFWq1 31 = aFFq1 31 := by decide +kernel
  have hb : bFWq1 31 = bFFq1 31 := by decide +kernel
  have hg : GFWq1 31 = GFFq1 31 := by decide +kernel
  have e0 : tabWq1 31 = tabFq1 31 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 32 = tabFq1 32 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_31

theorem dWq1_32 : dateOK (2 ^ 32) (ppFWq1 32) (aFWq1 32) (bFWq1 32) (GFWq1 32) 32
    (tabWq1 33) (tabWq1 32) := by
  have hw0 : (widWq1).getD 32 0 = (widFq1).getD 32 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 32 0 = (rowsFq1).getD 32 0 := by decide +kernel
  have hw1 : (widWq1).getD 33 0 = (widFq1).getD 33 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 33 0 = (rowsFq1).getD 33 0 := by decide +kernel
  have hp : ppFWq1 32 = ppFFq1 32 := by decide +kernel
  have ha : aFWq1 32 = aFFq1 32 := by decide +kernel
  have hb : bFWq1 32 = bFFq1 32 := by decide +kernel
  have hg : GFWq1 32 = GFFq1 32 := by decide +kernel
  have e0 : tabWq1 32 = tabFq1 32 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 33 = tabFq1 33 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_32

theorem dWq1_33 : dateOK (2 ^ 32) (ppFWq1 33) (aFWq1 33) (bFWq1 33) (GFWq1 33) 33
    (tabWq1 34) (tabWq1 33) := by
  have hw0 : (widWq1).getD 33 0 = (widFq1).getD 33 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 33 0 = (rowsFq1).getD 33 0 := by decide +kernel
  have hw1 : (widWq1).getD 34 0 = (widFq1).getD 34 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 34 0 = (rowsFq1).getD 34 0 := by decide +kernel
  have hp : ppFWq1 33 = ppFFq1 33 := by decide +kernel
  have ha : aFWq1 33 = aFFq1 33 := by decide +kernel
  have hb : bFWq1 33 = bFFq1 33 := by decide +kernel
  have hg : GFWq1 33 = GFFq1 33 := by decide +kernel
  have e0 : tabWq1 33 = tabFq1 33 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 34 = tabFq1 34 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_33

theorem dWq1_34 : dateOK (2 ^ 32) (ppFWq1 34) (aFWq1 34) (bFWq1 34) (GFWq1 34) 34
    (tabWq1 35) (tabWq1 34) := by
  have hw0 : (widWq1).getD 34 0 = (widFq1).getD 34 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 34 0 = (rowsFq1).getD 34 0 := by decide +kernel
  have hw1 : (widWq1).getD 35 0 = (widFq1).getD 35 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 35 0 = (rowsFq1).getD 35 0 := by decide +kernel
  have hp : ppFWq1 34 = ppFFq1 34 := by decide +kernel
  have ha : aFWq1 34 = aFFq1 34 := by decide +kernel
  have hb : bFWq1 34 = bFFq1 34 := by decide +kernel
  have hg : GFWq1 34 = GFFq1 34 := by decide +kernel
  have e0 : tabWq1 34 = tabFq1 34 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 35 = tabFq1 35 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_34

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

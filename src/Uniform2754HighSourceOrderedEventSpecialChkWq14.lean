import Uniform2754HighSourceOrderedEventSpecialDataWq1
import Uniform2754HighSourceOrderedEventSpecialChkFq14
/-!
Per-date checks of the shared table Wq1, dates 20..24 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq1_20 : dateOK (2 ^ 32) (ppFWq1 20) (aFWq1 20) (bFWq1 20) (GFWq1 20) 20
    (tabWq1 21) (tabWq1 20) := by
  have hw0 : (widWq1).getD 20 0 = (widFq1).getD 20 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 20 0 = (rowsFq1).getD 20 0 := by decide +kernel
  have hw1 : (widWq1).getD 21 0 = (widFq1).getD 21 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 21 0 = (rowsFq1).getD 21 0 := by decide +kernel
  have hp : ppFWq1 20 = ppFFq1 20 := by decide +kernel
  have ha : aFWq1 20 = aFFq1 20 := by decide +kernel
  have hb : bFWq1 20 = bFFq1 20 := by decide +kernel
  have hg : GFWq1 20 = GFFq1 20 := by decide +kernel
  have e0 : tabWq1 20 = tabFq1 20 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 21 = tabFq1 21 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_20

theorem dWq1_21 : dateOK (2 ^ 32) (ppFWq1 21) (aFWq1 21) (bFWq1 21) (GFWq1 21) 21
    (tabWq1 22) (tabWq1 21) := by
  have hw0 : (widWq1).getD 21 0 = (widFq1).getD 21 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 21 0 = (rowsFq1).getD 21 0 := by decide +kernel
  have hw1 : (widWq1).getD 22 0 = (widFq1).getD 22 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 22 0 = (rowsFq1).getD 22 0 := by decide +kernel
  have hp : ppFWq1 21 = ppFFq1 21 := by decide +kernel
  have ha : aFWq1 21 = aFFq1 21 := by decide +kernel
  have hb : bFWq1 21 = bFFq1 21 := by decide +kernel
  have hg : GFWq1 21 = GFFq1 21 := by decide +kernel
  have e0 : tabWq1 21 = tabFq1 21 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 22 = tabFq1 22 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_21

theorem dWq1_22 : dateOK (2 ^ 32) (ppFWq1 22) (aFWq1 22) (bFWq1 22) (GFWq1 22) 22
    (tabWq1 23) (tabWq1 22) := by
  have hw0 : (widWq1).getD 22 0 = (widFq1).getD 22 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 22 0 = (rowsFq1).getD 22 0 := by decide +kernel
  have hw1 : (widWq1).getD 23 0 = (widFq1).getD 23 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 23 0 = (rowsFq1).getD 23 0 := by decide +kernel
  have hp : ppFWq1 22 = ppFFq1 22 := by decide +kernel
  have ha : aFWq1 22 = aFFq1 22 := by decide +kernel
  have hb : bFWq1 22 = bFFq1 22 := by decide +kernel
  have hg : GFWq1 22 = GFFq1 22 := by decide +kernel
  have e0 : tabWq1 22 = tabFq1 22 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 23 = tabFq1 23 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_22

theorem dWq1_23 : dateOK (2 ^ 32) (ppFWq1 23) (aFWq1 23) (bFWq1 23) (GFWq1 23) 23
    (tabWq1 24) (tabWq1 23) := by
  have hw0 : (widWq1).getD 23 0 = (widFq1).getD 23 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 23 0 = (rowsFq1).getD 23 0 := by decide +kernel
  have hw1 : (widWq1).getD 24 0 = (widFq1).getD 24 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 24 0 = (rowsFq1).getD 24 0 := by decide +kernel
  have hp : ppFWq1 23 = ppFFq1 23 := by decide +kernel
  have ha : aFWq1 23 = aFFq1 23 := by decide +kernel
  have hb : bFWq1 23 = bFFq1 23 := by decide +kernel
  have hg : GFWq1 23 = GFFq1 23 := by decide +kernel
  have e0 : tabWq1 23 = tabFq1 23 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 24 = tabFq1 24 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_23

theorem dWq1_24 : dateOK (2 ^ 32) (ppFWq1 24) (aFWq1 24) (bFWq1 24) (GFWq1 24) 24
    (tabWq1 25) (tabWq1 24) := by
  have hw0 : (widWq1).getD 24 0 = (widFq1).getD 24 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 24 0 = (rowsFq1).getD 24 0 := by decide +kernel
  have hw1 : (widWq1).getD 25 0 = (widFq1).getD 25 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 25 0 = (rowsFq1).getD 25 0 := by decide +kernel
  have hp : ppFWq1 24 = ppFFq1 24 := by decide +kernel
  have ha : aFWq1 24 = aFFq1 24 := by decide +kernel
  have hb : bFWq1 24 = bFFq1 24 := by decide +kernel
  have hg : GFWq1 24 = GFFq1 24 := by decide +kernel
  have e0 : tabWq1 24 = tabFq1 24 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 25 = tabFq1 25 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_24

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

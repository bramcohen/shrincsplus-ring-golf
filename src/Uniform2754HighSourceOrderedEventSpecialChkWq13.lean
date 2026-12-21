import Uniform2754HighSourceOrderedEventSpecialDataWq1
import Uniform2754HighSourceOrderedEventSpecialChkFq13
/-!
Per-date checks of the shared table Wq1, dates 15..19 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq1_15 : dateOK (2 ^ 32) (ppFWq1 15) (aFWq1 15) (bFWq1 15) (GFWq1 15) 15
    (tabWq1 16) (tabWq1 15) := by
  have hw0 : (widWq1).getD 15 0 = (widFq1).getD 15 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 15 0 = (rowsFq1).getD 15 0 := by decide +kernel
  have hw1 : (widWq1).getD 16 0 = (widFq1).getD 16 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 16 0 = (rowsFq1).getD 16 0 := by decide +kernel
  have hp : ppFWq1 15 = ppFFq1 15 := by decide +kernel
  have ha : aFWq1 15 = aFFq1 15 := by decide +kernel
  have hb : bFWq1 15 = bFFq1 15 := by decide +kernel
  have hg : GFWq1 15 = GFFq1 15 := by decide +kernel
  have e0 : tabWq1 15 = tabFq1 15 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 16 = tabFq1 16 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_15

theorem dWq1_16 : dateOK (2 ^ 32) (ppFWq1 16) (aFWq1 16) (bFWq1 16) (GFWq1 16) 16
    (tabWq1 17) (tabWq1 16) := by
  have hw0 : (widWq1).getD 16 0 = (widFq1).getD 16 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 16 0 = (rowsFq1).getD 16 0 := by decide +kernel
  have hw1 : (widWq1).getD 17 0 = (widFq1).getD 17 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 17 0 = (rowsFq1).getD 17 0 := by decide +kernel
  have hp : ppFWq1 16 = ppFFq1 16 := by decide +kernel
  have ha : aFWq1 16 = aFFq1 16 := by decide +kernel
  have hb : bFWq1 16 = bFFq1 16 := by decide +kernel
  have hg : GFWq1 16 = GFFq1 16 := by decide +kernel
  have e0 : tabWq1 16 = tabFq1 16 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 17 = tabFq1 17 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_16

theorem dWq1_17 : dateOK (2 ^ 32) (ppFWq1 17) (aFWq1 17) (bFWq1 17) (GFWq1 17) 17
    (tabWq1 18) (tabWq1 17) := by
  have hw0 : (widWq1).getD 17 0 = (widFq1).getD 17 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 17 0 = (rowsFq1).getD 17 0 := by decide +kernel
  have hw1 : (widWq1).getD 18 0 = (widFq1).getD 18 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 18 0 = (rowsFq1).getD 18 0 := by decide +kernel
  have hp : ppFWq1 17 = ppFFq1 17 := by decide +kernel
  have ha : aFWq1 17 = aFFq1 17 := by decide +kernel
  have hb : bFWq1 17 = bFFq1 17 := by decide +kernel
  have hg : GFWq1 17 = GFFq1 17 := by decide +kernel
  have e0 : tabWq1 17 = tabFq1 17 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 18 = tabFq1 18 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_17

theorem dWq1_18 : dateOK (2 ^ 32) (ppFWq1 18) (aFWq1 18) (bFWq1 18) (GFWq1 18) 18
    (tabWq1 19) (tabWq1 18) := by
  have hw0 : (widWq1).getD 18 0 = (widFq1).getD 18 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 18 0 = (rowsFq1).getD 18 0 := by decide +kernel
  have hw1 : (widWq1).getD 19 0 = (widFq1).getD 19 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 19 0 = (rowsFq1).getD 19 0 := by decide +kernel
  have hp : ppFWq1 18 = ppFFq1 18 := by decide +kernel
  have ha : aFWq1 18 = aFFq1 18 := by decide +kernel
  have hb : bFWq1 18 = bFFq1 18 := by decide +kernel
  have hg : GFWq1 18 = GFFq1 18 := by decide +kernel
  have e0 : tabWq1 18 = tabFq1 18 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 19 = tabFq1 19 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_18

theorem dWq1_19 : dateOK (2 ^ 32) (ppFWq1 19) (aFWq1 19) (bFWq1 19) (GFWq1 19) 19
    (tabWq1 20) (tabWq1 19) := by
  have hw0 : (widWq1).getD 19 0 = (widFq1).getD 19 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 19 0 = (rowsFq1).getD 19 0 := by decide +kernel
  have hw1 : (widWq1).getD 20 0 = (widFq1).getD 20 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 20 0 = (rowsFq1).getD 20 0 := by decide +kernel
  have hp : ppFWq1 19 = ppFFq1 19 := by decide +kernel
  have ha : aFWq1 19 = aFFq1 19 := by decide +kernel
  have hb : bFWq1 19 = bFFq1 19 := by decide +kernel
  have hg : GFWq1 19 = GFFq1 19 := by decide +kernel
  have e0 : tabWq1 19 = tabFq1 19 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 20 = tabFq1 20 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_19

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

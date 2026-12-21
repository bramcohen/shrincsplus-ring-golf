import Uniform2754HighSourceOrderedEventSpecialDataWq1
import Uniform2754HighSourceOrderedEventSpecialChkFq12
/-!
Per-date checks of the shared table Wq1, dates 10..14 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq1_10 : dateOK (2 ^ 32) (ppFWq1 10) (aFWq1 10) (bFWq1 10) (GFWq1 10) 10
    (tabWq1 11) (tabWq1 10) := by
  have hw0 : (widWq1).getD 10 0 = (widFq1).getD 10 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 10 0 = (rowsFq1).getD 10 0 := by decide +kernel
  have hw1 : (widWq1).getD 11 0 = (widFq1).getD 11 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 11 0 = (rowsFq1).getD 11 0 := by decide +kernel
  have hp : ppFWq1 10 = ppFFq1 10 := by decide +kernel
  have ha : aFWq1 10 = aFFq1 10 := by decide +kernel
  have hb : bFWq1 10 = bFFq1 10 := by decide +kernel
  have hg : GFWq1 10 = GFFq1 10 := by decide +kernel
  have e0 : tabWq1 10 = tabFq1 10 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 11 = tabFq1 11 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_10

theorem dWq1_11 : dateOK (2 ^ 32) (ppFWq1 11) (aFWq1 11) (bFWq1 11) (GFWq1 11) 11
    (tabWq1 12) (tabWq1 11) := by
  have hw0 : (widWq1).getD 11 0 = (widFq1).getD 11 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 11 0 = (rowsFq1).getD 11 0 := by decide +kernel
  have hw1 : (widWq1).getD 12 0 = (widFq1).getD 12 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 12 0 = (rowsFq1).getD 12 0 := by decide +kernel
  have hp : ppFWq1 11 = ppFFq1 11 := by decide +kernel
  have ha : aFWq1 11 = aFFq1 11 := by decide +kernel
  have hb : bFWq1 11 = bFFq1 11 := by decide +kernel
  have hg : GFWq1 11 = GFFq1 11 := by decide +kernel
  have e0 : tabWq1 11 = tabFq1 11 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 12 = tabFq1 12 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_11

theorem dWq1_12 : dateOK (2 ^ 32) (ppFWq1 12) (aFWq1 12) (bFWq1 12) (GFWq1 12) 12
    (tabWq1 13) (tabWq1 12) := by
  have hw0 : (widWq1).getD 12 0 = (widFq1).getD 12 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 12 0 = (rowsFq1).getD 12 0 := by decide +kernel
  have hw1 : (widWq1).getD 13 0 = (widFq1).getD 13 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 13 0 = (rowsFq1).getD 13 0 := by decide +kernel
  have hp : ppFWq1 12 = ppFFq1 12 := by decide +kernel
  have ha : aFWq1 12 = aFFq1 12 := by decide +kernel
  have hb : bFWq1 12 = bFFq1 12 := by decide +kernel
  have hg : GFWq1 12 = GFFq1 12 := by decide +kernel
  have e0 : tabWq1 12 = tabFq1 12 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 13 = tabFq1 13 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_12

theorem dWq1_13 : dateOK (2 ^ 32) (ppFWq1 13) (aFWq1 13) (bFWq1 13) (GFWq1 13) 13
    (tabWq1 14) (tabWq1 13) := by
  have hw0 : (widWq1).getD 13 0 = (widFq1).getD 13 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 13 0 = (rowsFq1).getD 13 0 := by decide +kernel
  have hw1 : (widWq1).getD 14 0 = (widFq1).getD 14 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 14 0 = (rowsFq1).getD 14 0 := by decide +kernel
  have hp : ppFWq1 13 = ppFFq1 13 := by decide +kernel
  have ha : aFWq1 13 = aFFq1 13 := by decide +kernel
  have hb : bFWq1 13 = bFFq1 13 := by decide +kernel
  have hg : GFWq1 13 = GFFq1 13 := by decide +kernel
  have e0 : tabWq1 13 = tabFq1 13 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 14 = tabFq1 14 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_13

theorem dWq1_14 : dateOK (2 ^ 32) (ppFWq1 14) (aFWq1 14) (bFWq1 14) (GFWq1 14) 14
    (tabWq1 15) (tabWq1 14) := by
  have hw0 : (widWq1).getD 14 0 = (widFq1).getD 14 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 14 0 = (rowsFq1).getD 14 0 := by decide +kernel
  have hw1 : (widWq1).getD 15 0 = (widFq1).getD 15 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 15 0 = (rowsFq1).getD 15 0 := by decide +kernel
  have hp : ppFWq1 14 = ppFFq1 14 := by decide +kernel
  have ha : aFWq1 14 = aFFq1 14 := by decide +kernel
  have hb : bFWq1 14 = bFFq1 14 := by decide +kernel
  have hg : GFWq1 14 = GFFq1 14 := by decide +kernel
  have e0 : tabWq1 14 = tabFq1 14 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 15 = tabFq1 15 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_14

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

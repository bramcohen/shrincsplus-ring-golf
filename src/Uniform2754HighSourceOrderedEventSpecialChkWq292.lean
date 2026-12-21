import Uniform2754HighSourceOrderedEventSpecialDataWq29
import Uniform2754HighSourceOrderedEventSpecialChkFq292
/-!
Per-date checks of the shared table Wq29, dates 10..14 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq29_10 : dateOK (2 ^ 32) (ppFWq29 10) (aFWq29 10) (bFWq29 10) (GFWq29 10) 10
    (tabWq29 11) (tabWq29 10) := by
  have hw0 : (widWq29).getD 10 0 = (widFq29).getD 10 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 10 0 = (rowsFq29).getD 10 0 := by decide +kernel
  have hw1 : (widWq29).getD 11 0 = (widFq29).getD 11 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 11 0 = (rowsFq29).getD 11 0 := by decide +kernel
  have hp : ppFWq29 10 = ppFFq29 10 := by decide +kernel
  have ha : aFWq29 10 = aFFq29 10 := by decide +kernel
  have hb : bFWq29 10 = bFFq29 10 := by decide +kernel
  have hg : GFWq29 10 = GFFq29 10 := by decide +kernel
  have e0 : tabWq29 10 = tabFq29 10 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 11 = tabFq29 11 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_10

theorem dWq29_11 : dateOK (2 ^ 32) (ppFWq29 11) (aFWq29 11) (bFWq29 11) (GFWq29 11) 11
    (tabWq29 12) (tabWq29 11) := by
  have hw0 : (widWq29).getD 11 0 = (widFq29).getD 11 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 11 0 = (rowsFq29).getD 11 0 := by decide +kernel
  have hw1 : (widWq29).getD 12 0 = (widFq29).getD 12 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 12 0 = (rowsFq29).getD 12 0 := by decide +kernel
  have hp : ppFWq29 11 = ppFFq29 11 := by decide +kernel
  have ha : aFWq29 11 = aFFq29 11 := by decide +kernel
  have hb : bFWq29 11 = bFFq29 11 := by decide +kernel
  have hg : GFWq29 11 = GFFq29 11 := by decide +kernel
  have e0 : tabWq29 11 = tabFq29 11 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 12 = tabFq29 12 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_11

theorem dWq29_12 : dateOK (2 ^ 32) (ppFWq29 12) (aFWq29 12) (bFWq29 12) (GFWq29 12) 12
    (tabWq29 13) (tabWq29 12) := by
  have hw0 : (widWq29).getD 12 0 = (widFq29).getD 12 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 12 0 = (rowsFq29).getD 12 0 := by decide +kernel
  have hw1 : (widWq29).getD 13 0 = (widFq29).getD 13 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 13 0 = (rowsFq29).getD 13 0 := by decide +kernel
  have hp : ppFWq29 12 = ppFFq29 12 := by decide +kernel
  have ha : aFWq29 12 = aFFq29 12 := by decide +kernel
  have hb : bFWq29 12 = bFFq29 12 := by decide +kernel
  have hg : GFWq29 12 = GFFq29 12 := by decide +kernel
  have e0 : tabWq29 12 = tabFq29 12 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 13 = tabFq29 13 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_12

theorem dWq29_13 : dateOK (2 ^ 32) (ppFWq29 13) (aFWq29 13) (bFWq29 13) (GFWq29 13) 13
    (tabWq29 14) (tabWq29 13) := by
  have hw0 : (widWq29).getD 13 0 = (widFq29).getD 13 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 13 0 = (rowsFq29).getD 13 0 := by decide +kernel
  have hw1 : (widWq29).getD 14 0 = (widFq29).getD 14 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 14 0 = (rowsFq29).getD 14 0 := by decide +kernel
  have hp : ppFWq29 13 = ppFFq29 13 := by decide +kernel
  have ha : aFWq29 13 = aFFq29 13 := by decide +kernel
  have hb : bFWq29 13 = bFFq29 13 := by decide +kernel
  have hg : GFWq29 13 = GFFq29 13 := by decide +kernel
  have e0 : tabWq29 13 = tabFq29 13 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 14 = tabFq29 14 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_13

theorem dWq29_14 : dateOK (2 ^ 32) (ppFWq29 14) (aFWq29 14) (bFWq29 14) (GFWq29 14) 14
    (tabWq29 15) (tabWq29 14) := by
  have hw0 : (widWq29).getD 14 0 = (widFq29).getD 14 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 14 0 = (rowsFq29).getD 14 0 := by decide +kernel
  have hw1 : (widWq29).getD 15 0 = (widFq29).getD 15 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 15 0 = (rowsFq29).getD 15 0 := by decide +kernel
  have hp : ppFWq29 14 = ppFFq29 14 := by decide +kernel
  have ha : aFWq29 14 = aFFq29 14 := by decide +kernel
  have hb : bFWq29 14 = bFFq29 14 := by decide +kernel
  have hg : GFWq29 14 = GFFq29 14 := by decide +kernel
  have e0 : tabWq29 14 = tabFq29 14 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 15 = tabFq29 15 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_14

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

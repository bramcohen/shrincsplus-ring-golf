import Uniform2754HighSourceOrderedEventSpecialDataWq29
import Uniform2754HighSourceOrderedEventSpecialChkFq295
/-!
Per-date checks of the shared table Wq29, dates 25..29 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq29_25 : dateOK (2 ^ 32) (ppFWq29 25) (aFWq29 25) (bFWq29 25) (GFWq29 25) 25
    (tabWq29 26) (tabWq29 25) := by
  have hw0 : (widWq29).getD 25 0 = (widFq29).getD 25 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 25 0 = (rowsFq29).getD 25 0 := by decide +kernel
  have hw1 : (widWq29).getD 26 0 = (widFq29).getD 26 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 26 0 = (rowsFq29).getD 26 0 := by decide +kernel
  have hp : ppFWq29 25 = ppFFq29 25 := by decide +kernel
  have ha : aFWq29 25 = aFFq29 25 := by decide +kernel
  have hb : bFWq29 25 = bFFq29 25 := by decide +kernel
  have hg : GFWq29 25 = GFFq29 25 := by decide +kernel
  have e0 : tabWq29 25 = tabFq29 25 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 26 = tabFq29 26 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_25

theorem dWq29_26 : dateOK (2 ^ 32) (ppFWq29 26) (aFWq29 26) (bFWq29 26) (GFWq29 26) 26
    (tabWq29 27) (tabWq29 26) := by
  have hw0 : (widWq29).getD 26 0 = (widFq29).getD 26 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 26 0 = (rowsFq29).getD 26 0 := by decide +kernel
  have hw1 : (widWq29).getD 27 0 = (widFq29).getD 27 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 27 0 = (rowsFq29).getD 27 0 := by decide +kernel
  have hp : ppFWq29 26 = ppFFq29 26 := by decide +kernel
  have ha : aFWq29 26 = aFFq29 26 := by decide +kernel
  have hb : bFWq29 26 = bFFq29 26 := by decide +kernel
  have hg : GFWq29 26 = GFFq29 26 := by decide +kernel
  have e0 : tabWq29 26 = tabFq29 26 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 27 = tabFq29 27 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_26

theorem dWq29_27 : dateOK (2 ^ 32) (ppFWq29 27) (aFWq29 27) (bFWq29 27) (GFWq29 27) 27
    (tabWq29 28) (tabWq29 27) := by
  have hw0 : (widWq29).getD 27 0 = (widFq29).getD 27 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 27 0 = (rowsFq29).getD 27 0 := by decide +kernel
  have hw1 : (widWq29).getD 28 0 = (widFq29).getD 28 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 28 0 = (rowsFq29).getD 28 0 := by decide +kernel
  have hp : ppFWq29 27 = ppFFq29 27 := by decide +kernel
  have ha : aFWq29 27 = aFFq29 27 := by decide +kernel
  have hb : bFWq29 27 = bFFq29 27 := by decide +kernel
  have hg : GFWq29 27 = GFFq29 27 := by decide +kernel
  have e0 : tabWq29 27 = tabFq29 27 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 28 = tabFq29 28 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_27

theorem dWq29_28 : dateOK (2 ^ 32) (ppFWq29 28) (aFWq29 28) (bFWq29 28) (GFWq29 28) 28
    (tabWq29 29) (tabWq29 28) := by
  have hw0 : (widWq29).getD 28 0 = (widFq29).getD 28 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 28 0 = (rowsFq29).getD 28 0 := by decide +kernel
  have hw1 : (widWq29).getD 29 0 = (widFq29).getD 29 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 29 0 = (rowsFq29).getD 29 0 := by decide +kernel
  have hp : ppFWq29 28 = ppFFq29 28 := by decide +kernel
  have ha : aFWq29 28 = aFFq29 28 := by decide +kernel
  have hb : bFWq29 28 = bFFq29 28 := by decide +kernel
  have hg : GFWq29 28 = GFFq29 28 := by decide +kernel
  have e0 : tabWq29 28 = tabFq29 28 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 29 = tabFq29 29 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_28

theorem dWq29_29 : dateOK (2 ^ 32) (ppFWq29 29) (aFWq29 29) (bFWq29 29) (GFWq29 29) 29
    (tabWq29 30) (tabWq29 29) := by
  have hw0 : (widWq29).getD 29 0 = (widFq29).getD 29 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 29 0 = (rowsFq29).getD 29 0 := by decide +kernel
  have hw1 : (widWq29).getD 30 0 = (widFq29).getD 30 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 30 0 = (rowsFq29).getD 30 0 := by decide +kernel
  have hp : ppFWq29 29 = ppFFq29 29 := by decide +kernel
  have ha : aFWq29 29 = aFFq29 29 := by decide +kernel
  have hb : bFWq29 29 = bFFq29 29 := by decide +kernel
  have hg : GFWq29 29 = GFFq29 29 := by decide +kernel
  have e0 : tabWq29 29 = tabFq29 29 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 30 = tabFq29 30 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_29

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

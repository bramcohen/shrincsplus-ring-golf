import Uniform2754HighSourceOrderedEventSpecialDataWq29
import Uniform2754HighSourceOrderedEventSpecialChkFq293
/-!
Per-date checks of the shared table Wq29, dates 15..19 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq29_15 : dateOK (2 ^ 32) (ppFWq29 15) (aFWq29 15) (bFWq29 15) (GFWq29 15) 15
    (tabWq29 16) (tabWq29 15) := by
  have hw0 : (widWq29).getD 15 0 = (widFq29).getD 15 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 15 0 = (rowsFq29).getD 15 0 := by decide +kernel
  have hw1 : (widWq29).getD 16 0 = (widFq29).getD 16 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 16 0 = (rowsFq29).getD 16 0 := by decide +kernel
  have hp : ppFWq29 15 = ppFFq29 15 := by decide +kernel
  have ha : aFWq29 15 = aFFq29 15 := by decide +kernel
  have hb : bFWq29 15 = bFFq29 15 := by decide +kernel
  have hg : GFWq29 15 = GFFq29 15 := by decide +kernel
  have e0 : tabWq29 15 = tabFq29 15 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 16 = tabFq29 16 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_15

theorem dWq29_16 : dateOK (2 ^ 32) (ppFWq29 16) (aFWq29 16) (bFWq29 16) (GFWq29 16) 16
    (tabWq29 17) (tabWq29 16) := by
  have hw0 : (widWq29).getD 16 0 = (widFq29).getD 16 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 16 0 = (rowsFq29).getD 16 0 := by decide +kernel
  have hw1 : (widWq29).getD 17 0 = (widFq29).getD 17 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 17 0 = (rowsFq29).getD 17 0 := by decide +kernel
  have hp : ppFWq29 16 = ppFFq29 16 := by decide +kernel
  have ha : aFWq29 16 = aFFq29 16 := by decide +kernel
  have hb : bFWq29 16 = bFFq29 16 := by decide +kernel
  have hg : GFWq29 16 = GFFq29 16 := by decide +kernel
  have e0 : tabWq29 16 = tabFq29 16 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 17 = tabFq29 17 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_16

theorem dWq29_17 : dateOK (2 ^ 32) (ppFWq29 17) (aFWq29 17) (bFWq29 17) (GFWq29 17) 17
    (tabWq29 18) (tabWq29 17) := by
  have hw0 : (widWq29).getD 17 0 = (widFq29).getD 17 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 17 0 = (rowsFq29).getD 17 0 := by decide +kernel
  have hw1 : (widWq29).getD 18 0 = (widFq29).getD 18 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 18 0 = (rowsFq29).getD 18 0 := by decide +kernel
  have hp : ppFWq29 17 = ppFFq29 17 := by decide +kernel
  have ha : aFWq29 17 = aFFq29 17 := by decide +kernel
  have hb : bFWq29 17 = bFFq29 17 := by decide +kernel
  have hg : GFWq29 17 = GFFq29 17 := by decide +kernel
  have e0 : tabWq29 17 = tabFq29 17 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 18 = tabFq29 18 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_17

theorem dWq29_18 : dateOK (2 ^ 32) (ppFWq29 18) (aFWq29 18) (bFWq29 18) (GFWq29 18) 18
    (tabWq29 19) (tabWq29 18) := by
  have hw0 : (widWq29).getD 18 0 = (widFq29).getD 18 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 18 0 = (rowsFq29).getD 18 0 := by decide +kernel
  have hw1 : (widWq29).getD 19 0 = (widFq29).getD 19 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 19 0 = (rowsFq29).getD 19 0 := by decide +kernel
  have hp : ppFWq29 18 = ppFFq29 18 := by decide +kernel
  have ha : aFWq29 18 = aFFq29 18 := by decide +kernel
  have hb : bFWq29 18 = bFFq29 18 := by decide +kernel
  have hg : GFWq29 18 = GFFq29 18 := by decide +kernel
  have e0 : tabWq29 18 = tabFq29 18 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 19 = tabFq29 19 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_18

theorem dWq29_19 : dateOK (2 ^ 32) (ppFWq29 19) (aFWq29 19) (bFWq29 19) (GFWq29 19) 19
    (tabWq29 20) (tabWq29 19) := by
  have hw0 : (widWq29).getD 19 0 = (widFq29).getD 19 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 19 0 = (rowsFq29).getD 19 0 := by decide +kernel
  have hw1 : (widWq29).getD 20 0 = (widFq29).getD 20 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 20 0 = (rowsFq29).getD 20 0 := by decide +kernel
  have hp : ppFWq29 19 = ppFFq29 19 := by decide +kernel
  have ha : aFWq29 19 = aFFq29 19 := by decide +kernel
  have hb : bFWq29 19 = bFFq29 19 := by decide +kernel
  have hg : GFWq29 19 = GFFq29 19 := by decide +kernel
  have e0 : tabWq29 19 = tabFq29 19 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 20 = tabFq29 20 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_19

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

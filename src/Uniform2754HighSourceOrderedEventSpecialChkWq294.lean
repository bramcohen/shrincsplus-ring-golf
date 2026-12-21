import Uniform2754HighSourceOrderedEventSpecialDataWq29
import Uniform2754HighSourceOrderedEventSpecialChkFq294
/-!
Per-date checks of the shared table Wq29, dates 20..24 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq29_20 : dateOK (2 ^ 32) (ppFWq29 20) (aFWq29 20) (bFWq29 20) (GFWq29 20) 20
    (tabWq29 21) (tabWq29 20) := by
  have hw0 : (widWq29).getD 20 0 = (widFq29).getD 20 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 20 0 = (rowsFq29).getD 20 0 := by decide +kernel
  have hw1 : (widWq29).getD 21 0 = (widFq29).getD 21 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 21 0 = (rowsFq29).getD 21 0 := by decide +kernel
  have hp : ppFWq29 20 = ppFFq29 20 := by decide +kernel
  have ha : aFWq29 20 = aFFq29 20 := by decide +kernel
  have hb : bFWq29 20 = bFFq29 20 := by decide +kernel
  have hg : GFWq29 20 = GFFq29 20 := by decide +kernel
  have e0 : tabWq29 20 = tabFq29 20 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 21 = tabFq29 21 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_20

theorem dWq29_21 : dateOK (2 ^ 32) (ppFWq29 21) (aFWq29 21) (bFWq29 21) (GFWq29 21) 21
    (tabWq29 22) (tabWq29 21) := by
  have hw0 : (widWq29).getD 21 0 = (widFq29).getD 21 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 21 0 = (rowsFq29).getD 21 0 := by decide +kernel
  have hw1 : (widWq29).getD 22 0 = (widFq29).getD 22 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 22 0 = (rowsFq29).getD 22 0 := by decide +kernel
  have hp : ppFWq29 21 = ppFFq29 21 := by decide +kernel
  have ha : aFWq29 21 = aFFq29 21 := by decide +kernel
  have hb : bFWq29 21 = bFFq29 21 := by decide +kernel
  have hg : GFWq29 21 = GFFq29 21 := by decide +kernel
  have e0 : tabWq29 21 = tabFq29 21 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 22 = tabFq29 22 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_21

theorem dWq29_22 : dateOK (2 ^ 32) (ppFWq29 22) (aFWq29 22) (bFWq29 22) (GFWq29 22) 22
    (tabWq29 23) (tabWq29 22) := by
  have hw0 : (widWq29).getD 22 0 = (widFq29).getD 22 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 22 0 = (rowsFq29).getD 22 0 := by decide +kernel
  have hw1 : (widWq29).getD 23 0 = (widFq29).getD 23 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 23 0 = (rowsFq29).getD 23 0 := by decide +kernel
  have hp : ppFWq29 22 = ppFFq29 22 := by decide +kernel
  have ha : aFWq29 22 = aFFq29 22 := by decide +kernel
  have hb : bFWq29 22 = bFFq29 22 := by decide +kernel
  have hg : GFWq29 22 = GFFq29 22 := by decide +kernel
  have e0 : tabWq29 22 = tabFq29 22 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 23 = tabFq29 23 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_22

theorem dWq29_23 : dateOK (2 ^ 32) (ppFWq29 23) (aFWq29 23) (bFWq29 23) (GFWq29 23) 23
    (tabWq29 24) (tabWq29 23) := by
  have hw0 : (widWq29).getD 23 0 = (widFq29).getD 23 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 23 0 = (rowsFq29).getD 23 0 := by decide +kernel
  have hw1 : (widWq29).getD 24 0 = (widFq29).getD 24 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 24 0 = (rowsFq29).getD 24 0 := by decide +kernel
  have hp : ppFWq29 23 = ppFFq29 23 := by decide +kernel
  have ha : aFWq29 23 = aFFq29 23 := by decide +kernel
  have hb : bFWq29 23 = bFFq29 23 := by decide +kernel
  have hg : GFWq29 23 = GFFq29 23 := by decide +kernel
  have e0 : tabWq29 23 = tabFq29 23 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 24 = tabFq29 24 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_23

theorem dWq29_24 : dateOK (2 ^ 32) (ppFWq29 24) (aFWq29 24) (bFWq29 24) (GFWq29 24) 24
    (tabWq29 25) (tabWq29 24) := by
  have hw0 : (widWq29).getD 24 0 = (widFq29).getD 24 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 24 0 = (rowsFq29).getD 24 0 := by decide +kernel
  have hw1 : (widWq29).getD 25 0 = (widFq29).getD 25 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 25 0 = (rowsFq29).getD 25 0 := by decide +kernel
  have hp : ppFWq29 24 = ppFFq29 24 := by decide +kernel
  have ha : aFWq29 24 = aFFq29 24 := by decide +kernel
  have hb : bFWq29 24 = bFFq29 24 := by decide +kernel
  have hg : GFWq29 24 = GFFq29 24 := by decide +kernel
  have e0 : tabWq29 24 = tabFq29 24 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 25 = tabFq29 25 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_24

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

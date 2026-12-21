import Uniform2754HighSourceOrderedEventSpecialDataWq29
import Uniform2754HighSourceOrderedEventSpecialChkFq296
/-!
Per-date checks of the shared table Wq29, dates 30..34 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq29_30 : dateOK (2 ^ 32) (ppFWq29 30) (aFWq29 30) (bFWq29 30) (GFWq29 30) 30
    (tabWq29 31) (tabWq29 30) := by
  have hw0 : (widWq29).getD 30 0 = (widFq29).getD 30 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 30 0 = (rowsFq29).getD 30 0 := by decide +kernel
  have hw1 : (widWq29).getD 31 0 = (widFq29).getD 31 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 31 0 = (rowsFq29).getD 31 0 := by decide +kernel
  have hp : ppFWq29 30 = ppFFq29 30 := by decide +kernel
  have ha : aFWq29 30 = aFFq29 30 := by decide +kernel
  have hb : bFWq29 30 = bFFq29 30 := by decide +kernel
  have hg : GFWq29 30 = GFFq29 30 := by decide +kernel
  have e0 : tabWq29 30 = tabFq29 30 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 31 = tabFq29 31 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_30

theorem dWq29_31 : dateOK (2 ^ 32) (ppFWq29 31) (aFWq29 31) (bFWq29 31) (GFWq29 31) 31
    (tabWq29 32) (tabWq29 31) := by
  have hw0 : (widWq29).getD 31 0 = (widFq29).getD 31 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 31 0 = (rowsFq29).getD 31 0 := by decide +kernel
  have hw1 : (widWq29).getD 32 0 = (widFq29).getD 32 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 32 0 = (rowsFq29).getD 32 0 := by decide +kernel
  have hp : ppFWq29 31 = ppFFq29 31 := by decide +kernel
  have ha : aFWq29 31 = aFFq29 31 := by decide +kernel
  have hb : bFWq29 31 = bFFq29 31 := by decide +kernel
  have hg : GFWq29 31 = GFFq29 31 := by decide +kernel
  have e0 : tabWq29 31 = tabFq29 31 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 32 = tabFq29 32 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_31

theorem dWq29_32 : dateOK (2 ^ 32) (ppFWq29 32) (aFWq29 32) (bFWq29 32) (GFWq29 32) 32
    (tabWq29 33) (tabWq29 32) := by
  have hw0 : (widWq29).getD 32 0 = (widFq29).getD 32 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 32 0 = (rowsFq29).getD 32 0 := by decide +kernel
  have hw1 : (widWq29).getD 33 0 = (widFq29).getD 33 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 33 0 = (rowsFq29).getD 33 0 := by decide +kernel
  have hp : ppFWq29 32 = ppFFq29 32 := by decide +kernel
  have ha : aFWq29 32 = aFFq29 32 := by decide +kernel
  have hb : bFWq29 32 = bFFq29 32 := by decide +kernel
  have hg : GFWq29 32 = GFFq29 32 := by decide +kernel
  have e0 : tabWq29 32 = tabFq29 32 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 33 = tabFq29 33 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_32

theorem dWq29_33 : dateOK (2 ^ 32) (ppFWq29 33) (aFWq29 33) (bFWq29 33) (GFWq29 33) 33
    (tabWq29 34) (tabWq29 33) := by
  have hw0 : (widWq29).getD 33 0 = (widFq29).getD 33 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 33 0 = (rowsFq29).getD 33 0 := by decide +kernel
  have hw1 : (widWq29).getD 34 0 = (widFq29).getD 34 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 34 0 = (rowsFq29).getD 34 0 := by decide +kernel
  have hp : ppFWq29 33 = ppFFq29 33 := by decide +kernel
  have ha : aFWq29 33 = aFFq29 33 := by decide +kernel
  have hb : bFWq29 33 = bFFq29 33 := by decide +kernel
  have hg : GFWq29 33 = GFFq29 33 := by decide +kernel
  have e0 : tabWq29 33 = tabFq29 33 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 34 = tabFq29 34 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_33

theorem dWq29_34 : dateOK (2 ^ 32) (ppFWq29 34) (aFWq29 34) (bFWq29 34) (GFWq29 34) 34
    (tabWq29 35) (tabWq29 34) := by
  have hw0 : (widWq29).getD 34 0 = (widFq29).getD 34 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 34 0 = (rowsFq29).getD 34 0 := by decide +kernel
  have hw1 : (widWq29).getD 35 0 = (widFq29).getD 35 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 35 0 = (rowsFq29).getD 35 0 := by decide +kernel
  have hp : ppFWq29 34 = ppFFq29 34 := by decide +kernel
  have ha : aFWq29 34 = aFFq29 34 := by decide +kernel
  have hb : bFWq29 34 = bFFq29 34 := by decide +kernel
  have hg : GFWq29 34 = GFFq29 34 := by decide +kernel
  have e0 : tabWq29 34 = tabFq29 34 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 35 = tabFq29 35 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_34

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

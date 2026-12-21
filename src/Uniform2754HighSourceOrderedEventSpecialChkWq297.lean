import Uniform2754HighSourceOrderedEventSpecialDataWq29
import Uniform2754HighSourceOrderedEventSpecialChkFq297
/-!
Per-date checks of the shared table Wq29, dates 35..39 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq29_35 : dateOK (2 ^ 32) (ppFWq29 35) (aFWq29 35) (bFWq29 35) (GFWq29 35) 35
    (tabWq29 36) (tabWq29 35) := by
  have hw0 : (widWq29).getD 35 0 = (widFq29).getD 35 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 35 0 = (rowsFq29).getD 35 0 := by decide +kernel
  have hw1 : (widWq29).getD 36 0 = (widFq29).getD 36 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 36 0 = (rowsFq29).getD 36 0 := by decide +kernel
  have hp : ppFWq29 35 = ppFFq29 35 := by decide +kernel
  have ha : aFWq29 35 = aFFq29 35 := by decide +kernel
  have hb : bFWq29 35 = bFFq29 35 := by decide +kernel
  have hg : GFWq29 35 = GFFq29 35 := by decide +kernel
  have e0 : tabWq29 35 = tabFq29 35 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 36 = tabFq29 36 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_35

theorem dWq29_36 : dateOK (2 ^ 32) (ppFWq29 36) (aFWq29 36) (bFWq29 36) (GFWq29 36) 36
    (tabWq29 37) (tabWq29 36) := by
  have hw0 : (widWq29).getD 36 0 = (widFq29).getD 36 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 36 0 = (rowsFq29).getD 36 0 := by decide +kernel
  have hw1 : (widWq29).getD 37 0 = (widFq29).getD 37 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 37 0 = (rowsFq29).getD 37 0 := by decide +kernel
  have hp : ppFWq29 36 = ppFFq29 36 := by decide +kernel
  have ha : aFWq29 36 = aFFq29 36 := by decide +kernel
  have hb : bFWq29 36 = bFFq29 36 := by decide +kernel
  have hg : GFWq29 36 = GFFq29 36 := by decide +kernel
  have e0 : tabWq29 36 = tabFq29 36 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 37 = tabFq29 37 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_36

theorem dWq29_37 : dateOK (2 ^ 32) (ppFWq29 37) (aFWq29 37) (bFWq29 37) (GFWq29 37) 37
    (tabWq29 38) (tabWq29 37) := by
  have hw0 : (widWq29).getD 37 0 = (widFq29).getD 37 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 37 0 = (rowsFq29).getD 37 0 := by decide +kernel
  have hw1 : (widWq29).getD 38 0 = (widFq29).getD 38 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 38 0 = (rowsFq29).getD 38 0 := by decide +kernel
  have hp : ppFWq29 37 = ppFFq29 37 := by decide +kernel
  have ha : aFWq29 37 = aFFq29 37 := by decide +kernel
  have hb : bFWq29 37 = bFFq29 37 := by decide +kernel
  have hg : GFWq29 37 = GFFq29 37 := by decide +kernel
  have e0 : tabWq29 37 = tabFq29 37 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 38 = tabFq29 38 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_37

theorem dWq29_38 : dateOK (2 ^ 32) (ppFWq29 38) (aFWq29 38) (bFWq29 38) (GFWq29 38) 38
    (tabWq29 39) (tabWq29 38) := by
  have hw0 : (widWq29).getD 38 0 = (widFq29).getD 38 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 38 0 = (rowsFq29).getD 38 0 := by decide +kernel
  have hw1 : (widWq29).getD 39 0 = (widFq29).getD 39 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 39 0 = (rowsFq29).getD 39 0 := by decide +kernel
  have hp : ppFWq29 38 = ppFFq29 38 := by decide +kernel
  have ha : aFWq29 38 = aFFq29 38 := by decide +kernel
  have hb : bFWq29 38 = bFFq29 38 := by decide +kernel
  have hg : GFWq29 38 = GFFq29 38 := by decide +kernel
  have e0 : tabWq29 38 = tabFq29 38 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 39 = tabFq29 39 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_38

theorem dWq29_39 : dateOK (2 ^ 32) (ppFWq29 39) (aFWq29 39) (bFWq29 39) (GFWq29 39) 39
    (tabWq29 40) (tabWq29 39) := by
  have hw0 : (widWq29).getD 39 0 = (widFq29).getD 39 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 39 0 = (rowsFq29).getD 39 0 := by decide +kernel
  have hw1 : (widWq29).getD 40 0 = (widFq29).getD 40 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 40 0 = (rowsFq29).getD 40 0 := by decide +kernel
  have hp : ppFWq29 39 = ppFFq29 39 := by decide +kernel
  have ha : aFWq29 39 = aFFq29 39 := by decide +kernel
  have hb : bFWq29 39 = bFFq29 39 := by decide +kernel
  have hg : GFWq29 39 = GFFq29 39 := by decide +kernel
  have e0 : tabWq29 39 = tabFq29 39 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 40 = tabFq29 40 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_39

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

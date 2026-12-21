import Uniform2754HighSourceOrderedEventSpecialDataWq29
import Uniform2754HighSourceOrderedEventSpecialChkFq298
/-!
Per-date checks of the shared table Wq29, dates 40..44 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq29_40 : dateOK (2 ^ 32) (ppFWq29 40) (aFWq29 40) (bFWq29 40) (GFWq29 40) 40
    (tabWq29 41) (tabWq29 40) := by
  have hw0 : (widWq29).getD 40 0 = (widFq29).getD 40 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 40 0 = (rowsFq29).getD 40 0 := by decide +kernel
  have hw1 : (widWq29).getD 41 0 = (widFq29).getD 41 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 41 0 = (rowsFq29).getD 41 0 := by decide +kernel
  have hp : ppFWq29 40 = ppFFq29 40 := by decide +kernel
  have ha : aFWq29 40 = aFFq29 40 := by decide +kernel
  have hb : bFWq29 40 = bFFq29 40 := by decide +kernel
  have hg : GFWq29 40 = GFFq29 40 := by decide +kernel
  have e0 : tabWq29 40 = tabFq29 40 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 41 = tabFq29 41 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_40

theorem dWq29_41 : dateOK (2 ^ 32) (ppFWq29 41) (aFWq29 41) (bFWq29 41) (GFWq29 41) 41
    (tabWq29 42) (tabWq29 41) := by
  have hw0 : (widWq29).getD 41 0 = (widFq29).getD 41 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 41 0 = (rowsFq29).getD 41 0 := by decide +kernel
  have hw1 : (widWq29).getD 42 0 = (widFq29).getD 42 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 42 0 = (rowsFq29).getD 42 0 := by decide +kernel
  have hp : ppFWq29 41 = ppFFq29 41 := by decide +kernel
  have ha : aFWq29 41 = aFFq29 41 := by decide +kernel
  have hb : bFWq29 41 = bFFq29 41 := by decide +kernel
  have hg : GFWq29 41 = GFFq29 41 := by decide +kernel
  have e0 : tabWq29 41 = tabFq29 41 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 42 = tabFq29 42 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_41

theorem dWq29_42 : dateOK (2 ^ 32) (ppFWq29 42) (aFWq29 42) (bFWq29 42) (GFWq29 42) 42
    (tabWq29 43) (tabWq29 42) := by
  have hw0 : (widWq29).getD 42 0 = (widFq29).getD 42 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 42 0 = (rowsFq29).getD 42 0 := by decide +kernel
  have hw1 : (widWq29).getD 43 0 = (widFq29).getD 43 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 43 0 = (rowsFq29).getD 43 0 := by decide +kernel
  have hp : ppFWq29 42 = ppFFq29 42 := by decide +kernel
  have ha : aFWq29 42 = aFFq29 42 := by decide +kernel
  have hb : bFWq29 42 = bFFq29 42 := by decide +kernel
  have hg : GFWq29 42 = GFFq29 42 := by decide +kernel
  have e0 : tabWq29 42 = tabFq29 42 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 43 = tabFq29 43 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_42

theorem dWq29_43 : dateOK (2 ^ 32) (ppFWq29 43) (aFWq29 43) (bFWq29 43) (GFWq29 43) 43
    (tabWq29 44) (tabWq29 43) := by
  have hw0 : (widWq29).getD 43 0 = (widFq29).getD 43 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 43 0 = (rowsFq29).getD 43 0 := by decide +kernel
  have hw1 : (widWq29).getD 44 0 = (widFq29).getD 44 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 44 0 = (rowsFq29).getD 44 0 := by decide +kernel
  have hp : ppFWq29 43 = ppFFq29 43 := by decide +kernel
  have ha : aFWq29 43 = aFFq29 43 := by decide +kernel
  have hb : bFWq29 43 = bFFq29 43 := by decide +kernel
  have hg : GFWq29 43 = GFFq29 43 := by decide +kernel
  have e0 : tabWq29 43 = tabFq29 43 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 44 = tabFq29 44 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_43

theorem dWq29_44 : dateOK (2 ^ 32) (ppFWq29 44) (aFWq29 44) (bFWq29 44) (GFWq29 44) 44
    (tabWq29 45) (tabWq29 44) := by
  have hw0 : (widWq29).getD 44 0 = (widFq29).getD 44 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 44 0 = (rowsFq29).getD 44 0 := by decide +kernel
  have hw1 : (widWq29).getD 45 0 = (widFq29).getD 45 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 45 0 = (rowsFq29).getD 45 0 := by decide +kernel
  have hp : ppFWq29 44 = ppFFq29 44 := by decide +kernel
  have ha : aFWq29 44 = aFFq29 44 := by decide +kernel
  have hb : bFWq29 44 = bFFq29 44 := by decide +kernel
  have hg : GFWq29 44 = GFFq29 44 := by decide +kernel
  have e0 : tabWq29 44 = tabFq29 44 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 45 = tabFq29 45 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_44

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

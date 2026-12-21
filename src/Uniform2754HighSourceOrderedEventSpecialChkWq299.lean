import Uniform2754HighSourceOrderedEventSpecialDataWq29
import Uniform2754HighSourceOrderedEventSpecialChkFq299
/-!
Per-date checks of the shared table Wq29, dates 45..45 (amine).  Each date is the corresponding check of table Fq29: the six data entries at dates t and t+1 are literally equal (checked by decide +kernel below).  Standard axioms only.  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq29_45 : dateOK (2 ^ 32) (ppFWq29 45) (aFWq29 45) (bFWq29 45) (GFWq29 45) 45
    (tabWq29 46) (tabWq29 45) := by
  have hw0 : (widWq29).getD 45 0 = (widFq29).getD 45 0 := by decide +kernel
  have hr0 : (rowsWq29).getD 45 0 = (rowsFq29).getD 45 0 := by decide +kernel
  have hw1 : (widWq29).getD 46 0 = (widFq29).getD 46 0 := by decide +kernel
  have hr1 : (rowsWq29).getD 46 0 = (rowsFq29).getD 46 0 := by decide +kernel
  have hp : ppFWq29 45 = ppFFq29 45 := by decide +kernel
  have ha : aFWq29 45 = aFFq29 45 := by decide +kernel
  have hb : bFWq29 45 = bFFq29 45 := by decide +kernel
  have hg : GFWq29 45 = GFFq29 45 := by decide +kernel
  have e0 : tabWq29 45 = tabFq29 45 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw0, hr0]
  have e1 : tabWq29 46 = tabFq29 46 := by
    funext d e; unfold tabWq29 tabFq29; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq29_45

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

import Uniform2754HighSourceOrderedEventSpecialDataWq1
import Uniform2754HighSourceOrderedEventSpecialChkFq19
/-!
Per-date checks of the shared table Wq1, dates 45..45 (amine).  Each date is the corresponding check of table Fq1: the six data entries at dates t and t+1 are literally equal (checked by decide +kernel below).  Standard axioms only.  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq1_45 : dateOK (2 ^ 32) (ppFWq1 45) (aFWq1 45) (bFWq1 45) (GFWq1 45) 45
    (tabWq1 46) (tabWq1 45) := by
  have hw0 : (widWq1).getD 45 0 = (widFq1).getD 45 0 := by decide +kernel
  have hr0 : (rowsWq1).getD 45 0 = (rowsFq1).getD 45 0 := by decide +kernel
  have hw1 : (widWq1).getD 46 0 = (widFq1).getD 46 0 := by decide +kernel
  have hr1 : (rowsWq1).getD 46 0 = (rowsFq1).getD 46 0 := by decide +kernel
  have hp : ppFWq1 45 = ppFFq1 45 := by decide +kernel
  have ha : aFWq1 45 = aFFq1 45 := by decide +kernel
  have hb : bFWq1 45 = bFFq1 45 := by decide +kernel
  have hg : GFWq1 45 = GFFq1 45 := by decide +kernel
  have e0 : tabWq1 45 = tabFq1 45 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw0, hr0]
  have e1 : tabWq1 46 = tabFq1 46 := by
    funext d e; unfold tabWq1 tabFq1; rw [hw1, hr1]
  rw [hp, ha, hb, hg, e0, e1]
  exact dFq1_45

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

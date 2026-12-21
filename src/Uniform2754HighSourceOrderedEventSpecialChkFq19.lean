import Uniform2754HighSourceOrderedEventSpecialDataFq1
/-!
Per-date checks of the shared table Fq1, dates 45..45 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq1_45 : dateOK (2 ^ 32) (ppFFq1 45) (aFFq1 45) (bFFq1 45) (GFFq1 45) 45
    (tabFq1 46) (tabFq1 45) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 45) ((widFq1).getD 46 0) ((rowsFq1).getD 46 0)
      ((widFq1).getD 45 0) ((rowsFq1).getD 45 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

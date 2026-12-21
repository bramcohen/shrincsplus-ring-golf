import Uniform2754HighSourceOrderedEventSpecialDataFq29
/-!
Per-date checks of the shared table Fq29, dates 45..45 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq29_45 : dateOK (2 ^ 32) (ppFFq29 45) (aFFq29 45) (bFFq29 45) (GFFq29 45) 45
    (tabFq29 46) (tabFq29 45) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 45) ((widFq29).getD 46 0) ((rowsFq29).getD 46 0)
      ((widFq29).getD 45 0) ((rowsFq29).getD 45 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

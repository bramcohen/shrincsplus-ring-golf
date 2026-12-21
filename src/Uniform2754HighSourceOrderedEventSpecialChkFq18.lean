import Uniform2754HighSourceOrderedEventSpecialDataFq1
/-!
Per-date checks of the shared table Fq1, dates 40..44 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq1_40 : dateOK (2 ^ 32) (ppFFq1 40) (aFFq1 40) (bFFq1 40) (GFFq1 40) 40
    (tabFq1 41) (tabFq1 40) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 40) ((widFq1).getD 41 0) ((rowsFq1).getD 41 0)
      ((widFq1).getD 40 0) ((rowsFq1).getD 40 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_41 : dateOK (2 ^ 32) (ppFFq1 41) (aFFq1 41) (bFFq1 41) (GFFq1 41) 41
    (tabFq1 42) (tabFq1 41) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 41) ((widFq1).getD 42 0) ((rowsFq1).getD 42 0)
      ((widFq1).getD 41 0) ((rowsFq1).getD 41 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_42 : dateOK (2 ^ 32) (ppFFq1 42) (aFFq1 42) (bFFq1 42) (GFFq1 42) 42
    (tabFq1 43) (tabFq1 42) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 42) ((widFq1).getD 43 0) ((rowsFq1).getD 43 0)
      ((widFq1).getD 42 0) ((rowsFq1).getD 42 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_43 : dateOK (2 ^ 32) (ppFFq1 43) (aFFq1 43) (bFFq1 43) (GFFq1 43) 43
    (tabFq1 44) (tabFq1 43) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 43) ((widFq1).getD 44 0) ((rowsFq1).getD 44 0)
      ((widFq1).getD 43 0) ((rowsFq1).getD 43 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_44 : dateOK (2 ^ 32) (ppFFq1 44) (aFFq1 44) (bFFq1 44) (GFFq1 44) 44
    (tabFq1 45) (tabFq1 44) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 44) ((widFq1).getD 45 0) ((rowsFq1).getD 45 0)
      ((widFq1).getD 44 0) ((rowsFq1).getD 44 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

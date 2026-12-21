import Uniform2754HighSourceOrderedEventSpecialDataFq1
/-!
Per-date checks of the shared table Fq1, dates 0..4 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq1_0 : dateOK (2 ^ 32) (ppFFq1 0) (aFFq1 0) (bFFq1 0) (GFFq1 0) 0
    (tabFq1 1) (tabFq1 0) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 0) ((widFq1).getD 1 0) ((rowsFq1).getD 1 0)
      ((widFq1).getD 0 0) ((rowsFq1).getD 0 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_1 : dateOK (2 ^ 32) (ppFFq1 1) (aFFq1 1) (bFFq1 1) (GFFq1 1) 1
    (tabFq1 2) (tabFq1 1) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 1) ((widFq1).getD 2 0) ((rowsFq1).getD 2 0)
      ((widFq1).getD 1 0) ((rowsFq1).getD 1 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_2 : dateOK (2 ^ 32) (ppFFq1 2) (aFFq1 2) (bFFq1 2) (GFFq1 2) 2
    (tabFq1 3) (tabFq1 2) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 2) ((widFq1).getD 3 0) ((rowsFq1).getD 3 0)
      ((widFq1).getD 2 0) ((rowsFq1).getD 2 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_3 : dateOK (2 ^ 32) (ppFFq1 3) (aFFq1 3) (bFFq1 3) (GFFq1 3) 3
    (tabFq1 4) (tabFq1 3) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 3) ((widFq1).getD 4 0) ((rowsFq1).getD 4 0)
      ((widFq1).getD 3 0) ((rowsFq1).getD 3 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_4 : dateOK (2 ^ 32) (ppFFq1 4) (aFFq1 4) (bFFq1 4) (GFFq1 4) 4
    (tabFq1 5) (tabFq1 4) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 4) ((widFq1).getD 5 0) ((rowsFq1).getD 5 0)
      ((widFq1).getD 4 0) ((rowsFq1).getD 4 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

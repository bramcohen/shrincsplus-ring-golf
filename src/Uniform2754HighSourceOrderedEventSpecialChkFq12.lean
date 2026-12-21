import Uniform2754HighSourceOrderedEventSpecialDataFq1
/-!
Per-date checks of the shared table Fq1, dates 10..14 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq1_10 : dateOK (2 ^ 32) (ppFFq1 10) (aFFq1 10) (bFFq1 10) (GFFq1 10) 10
    (tabFq1 11) (tabFq1 10) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 10) ((widFq1).getD 11 0) ((rowsFq1).getD 11 0)
      ((widFq1).getD 10 0) ((rowsFq1).getD 10 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_11 : dateOK (2 ^ 32) (ppFFq1 11) (aFFq1 11) (bFFq1 11) (GFFq1 11) 11
    (tabFq1 12) (tabFq1 11) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 11) ((widFq1).getD 12 0) ((rowsFq1).getD 12 0)
      ((widFq1).getD 11 0) ((rowsFq1).getD 11 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_12 : dateOK (2 ^ 32) (ppFFq1 12) (aFFq1 12) (bFFq1 12) (GFFq1 12) 12
    (tabFq1 13) (tabFq1 12) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 12) ((widFq1).getD 13 0) ((rowsFq1).getD 13 0)
      ((widFq1).getD 12 0) ((rowsFq1).getD 12 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_13 : dateOK (2 ^ 32) (ppFFq1 13) (aFFq1 13) (bFFq1 13) (GFFq1 13) 13
    (tabFq1 14) (tabFq1 13) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 13) ((widFq1).getD 14 0) ((rowsFq1).getD 14 0)
      ((widFq1).getD 13 0) ((rowsFq1).getD 13 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_14 : dateOK (2 ^ 32) (ppFFq1 14) (aFFq1 14) (bFFq1 14) (GFFq1 14) 14
    (tabFq1 15) (tabFq1 14) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 14) ((widFq1).getD 15 0) ((rowsFq1).getD 15 0)
      ((widFq1).getD 14 0) ((rowsFq1).getD 14 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

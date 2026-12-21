import Uniform2754HighSourceOrderedEventSpecialDataFq1
/-!
Per-date checks of the shared table Fq1, dates 5..9 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq1_5 : dateOK (2 ^ 32) (ppFFq1 5) (aFFq1 5) (bFFq1 5) (GFFq1 5) 5
    (tabFq1 6) (tabFq1 5) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 5) ((widFq1).getD 6 0) ((rowsFq1).getD 6 0)
      ((widFq1).getD 5 0) ((rowsFq1).getD 5 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_6 : dateOK (2 ^ 32) (ppFFq1 6) (aFFq1 6) (bFFq1 6) (GFFq1 6) 6
    (tabFq1 7) (tabFq1 6) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 6) ((widFq1).getD 7 0) ((rowsFq1).getD 7 0)
      ((widFq1).getD 6 0) ((rowsFq1).getD 6 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_7 : dateOK (2 ^ 32) (ppFFq1 7) (aFFq1 7) (bFFq1 7) (GFFq1 7) 7
    (tabFq1 8) (tabFq1 7) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 7) ((widFq1).getD 8 0) ((rowsFq1).getD 8 0)
      ((widFq1).getD 7 0) ((rowsFq1).getD 7 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_8 : dateOK (2 ^ 32) (ppFFq1 8) (aFFq1 8) (bFFq1 8) (GFFq1 8) 8
    (tabFq1 9) (tabFq1 8) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 8) ((widFq1).getD 9 0) ((rowsFq1).getD 9 0)
      ((widFq1).getD 8 0) ((rowsFq1).getD 8 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_9 : dateOK (2 ^ 32) (ppFFq1 9) (aFFq1 9) (bFFq1 9) (GFFq1 9) 9
    (tabFq1 10) (tabFq1 9) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 9) ((widFq1).getD 10 0) ((rowsFq1).getD 10 0)
      ((widFq1).getD 9 0) ((rowsFq1).getD 9 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

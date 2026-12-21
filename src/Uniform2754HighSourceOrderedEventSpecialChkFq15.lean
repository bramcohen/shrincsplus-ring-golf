import Uniform2754HighSourceOrderedEventSpecialDataFq1
/-!
Per-date checks of the shared table Fq1, dates 25..29 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq1_25 : dateOK (2 ^ 32) (ppFFq1 25) (aFFq1 25) (bFFq1 25) (GFFq1 25) 25
    (tabFq1 26) (tabFq1 25) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 25) ((widFq1).getD 26 0) ((rowsFq1).getD 26 0)
      ((widFq1).getD 25 0) ((rowsFq1).getD 25 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_26 : dateOK (2 ^ 32) (ppFFq1 26) (aFFq1 26) (bFFq1 26) (GFFq1 26) 26
    (tabFq1 27) (tabFq1 26) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 26) ((widFq1).getD 27 0) ((rowsFq1).getD 27 0)
      ((widFq1).getD 26 0) ((rowsFq1).getD 26 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_27 : dateOK (2 ^ 32) (ppFFq1 27) (aFFq1 27) (bFFq1 27) (GFFq1 27) 27
    (tabFq1 28) (tabFq1 27) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 27) ((widFq1).getD 28 0) ((rowsFq1).getD 28 0)
      ((widFq1).getD 27 0) ((rowsFq1).getD 27 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_28 : dateOK (2 ^ 32) (ppFFq1 28) (aFFq1 28) (bFFq1 28) (GFFq1 28) 28
    (tabFq1 29) (tabFq1 28) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 28) ((widFq1).getD 29 0) ((rowsFq1).getD 29 0)
      ((widFq1).getD 28 0) ((rowsFq1).getD 28 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_29 : dateOK (2 ^ 32) (ppFFq1 29) (aFFq1 29) (bFFq1 29) (GFFq1 29) 29
    (tabFq1 30) (tabFq1 29) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 29) ((widFq1).getD 30 0) ((rowsFq1).getD 30 0)
      ((widFq1).getD 29 0) ((rowsFq1).getD 29 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

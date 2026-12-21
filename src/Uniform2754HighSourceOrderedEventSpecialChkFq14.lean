import Uniform2754HighSourceOrderedEventSpecialDataFq1
/-!
Per-date checks of the shared table Fq1, dates 20..24 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq1_20 : dateOK (2 ^ 32) (ppFFq1 20) (aFFq1 20) (bFFq1 20) (GFFq1 20) 20
    (tabFq1 21) (tabFq1 20) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 20) ((widFq1).getD 21 0) ((rowsFq1).getD 21 0)
      ((widFq1).getD 20 0) ((rowsFq1).getD 20 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_21 : dateOK (2 ^ 32) (ppFFq1 21) (aFFq1 21) (bFFq1 21) (GFFq1 21) 21
    (tabFq1 22) (tabFq1 21) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 21) ((widFq1).getD 22 0) ((rowsFq1).getD 22 0)
      ((widFq1).getD 21 0) ((rowsFq1).getD 21 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_22 : dateOK (2 ^ 32) (ppFFq1 22) (aFFq1 22) (bFFq1 22) (GFFq1 22) 22
    (tabFq1 23) (tabFq1 22) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 22) ((widFq1).getD 23 0) ((rowsFq1).getD 23 0)
      ((widFq1).getD 22 0) ((rowsFq1).getD 22 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_23 : dateOK (2 ^ 32) (ppFFq1 23) (aFFq1 23) (bFFq1 23) (GFFq1 23) 23
    (tabFq1 24) (tabFq1 23) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 23) ((widFq1).getD 24 0) ((rowsFq1).getD 24 0)
      ((widFq1).getD 23 0) ((rowsFq1).getD 23 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_24 : dateOK (2 ^ 32) (ppFFq1 24) (aFFq1 24) (bFFq1 24) (GFFq1 24) 24
    (tabFq1 25) (tabFq1 24) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 24) ((widFq1).getD 25 0) ((rowsFq1).getD 25 0)
      ((widFq1).getD 24 0) ((rowsFq1).getD 24 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

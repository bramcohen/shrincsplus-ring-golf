import Uniform2754HighSourceOrderedEventSpecialDataFq1
/-!
Per-date checks of the shared table Fq1, dates 15..19 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq1_15 : dateOK (2 ^ 32) (ppFFq1 15) (aFFq1 15) (bFFq1 15) (GFFq1 15) 15
    (tabFq1 16) (tabFq1 15) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 15) ((widFq1).getD 16 0) ((rowsFq1).getD 16 0)
      ((widFq1).getD 15 0) ((rowsFq1).getD 15 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_16 : dateOK (2 ^ 32) (ppFFq1 16) (aFFq1 16) (bFFq1 16) (GFFq1 16) 16
    (tabFq1 17) (tabFq1 16) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 16) ((widFq1).getD 17 0) ((rowsFq1).getD 17 0)
      ((widFq1).getD 16 0) ((rowsFq1).getD 16 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_17 : dateOK (2 ^ 32) (ppFFq1 17) (aFFq1 17) (bFFq1 17) (GFFq1 17) 17
    (tabFq1 18) (tabFq1 17) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 17) ((widFq1).getD 18 0) ((rowsFq1).getD 18 0)
      ((widFq1).getD 17 0) ((rowsFq1).getD 17 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_18 : dateOK (2 ^ 32) (ppFFq1 18) (aFFq1 18) (bFFq1 18) (GFFq1 18) 18
    (tabFq1 19) (tabFq1 18) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 18) ((widFq1).getD 19 0) ((rowsFq1).getD 19 0)
      ((widFq1).getD 18 0) ((rowsFq1).getD 18 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_19 : dateOK (2 ^ 32) (ppFFq1 19) (aFFq1 19) (bFFq1 19) (GFFq1 19) 19
    (tabFq1 20) (tabFq1 19) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 19) ((widFq1).getD 20 0) ((rowsFq1).getD 20 0)
      ((widFq1).getD 19 0) ((rowsFq1).getD 19 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

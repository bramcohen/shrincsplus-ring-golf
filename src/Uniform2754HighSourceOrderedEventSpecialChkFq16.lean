import Uniform2754HighSourceOrderedEventSpecialDataFq1
/-!
Per-date checks of the shared table Fq1, dates 30..34 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq1_30 : dateOK (2 ^ 32) (ppFFq1 30) (aFFq1 30) (bFFq1 30) (GFFq1 30) 30
    (tabFq1 31) (tabFq1 30) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 30) ((widFq1).getD 31 0) ((rowsFq1).getD 31 0)
      ((widFq1).getD 30 0) ((rowsFq1).getD 30 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_31 : dateOK (2 ^ 32) (ppFFq1 31) (aFFq1 31) (bFFq1 31) (GFFq1 31) 31
    (tabFq1 32) (tabFq1 31) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 31) ((widFq1).getD 32 0) ((rowsFq1).getD 32 0)
      ((widFq1).getD 31 0) ((rowsFq1).getD 31 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_32 : dateOK (2 ^ 32) (ppFFq1 32) (aFFq1 32) (bFFq1 32) (GFFq1 32) 32
    (tabFq1 33) (tabFq1 32) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 32) ((widFq1).getD 33 0) ((rowsFq1).getD 33 0)
      ((widFq1).getD 32 0) ((rowsFq1).getD 32 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_33 : dateOK (2 ^ 32) (ppFFq1 33) (aFFq1 33) (bFFq1 33) (GFFq1 33) 33
    (tabFq1 34) (tabFq1 33) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 33) ((widFq1).getD 34 0) ((rowsFq1).getD 34 0)
      ((widFq1).getD 33 0) ((rowsFq1).getD 33 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_34 : dateOK (2 ^ 32) (ppFFq1 34) (aFFq1 34) (bFFq1 34) (GFFq1 34) 34
    (tabFq1 35) (tabFq1 34) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 34) ((widFq1).getD 35 0) ((rowsFq1).getD 35 0)
      ((widFq1).getD 34 0) ((rowsFq1).getD 34 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

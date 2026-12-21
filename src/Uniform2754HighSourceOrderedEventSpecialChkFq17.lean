import Uniform2754HighSourceOrderedEventSpecialDataFq1
/-!
Per-date checks of the shared table Fq1, dates 35..39 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq1_35 : dateOK (2 ^ 32) (ppFFq1 35) (aFFq1 35) (bFFq1 35) (GFFq1 35) 35
    (tabFq1 36) (tabFq1 35) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 35) ((widFq1).getD 36 0) ((rowsFq1).getD 36 0)
      ((widFq1).getD 35 0) ((rowsFq1).getD 35 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_36 : dateOK (2 ^ 32) (ppFFq1 36) (aFFq1 36) (bFFq1 36) (GFFq1 36) 36
    (tabFq1 37) (tabFq1 36) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 36) ((widFq1).getD 37 0) ((rowsFq1).getD 37 0)
      ((widFq1).getD 36 0) ((rowsFq1).getD 36 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_37 : dateOK (2 ^ 32) (ppFFq1 37) (aFFq1 37) (bFFq1 37) (GFFq1 37) 37
    (tabFq1 38) (tabFq1 37) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 37) ((widFq1).getD 38 0) ((rowsFq1).getD 38 0)
      ((widFq1).getD 37 0) ((rowsFq1).getD 37 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_38 : dateOK (2 ^ 32) (ppFFq1 38) (aFFq1 38) (bFFq1 38) (GFFq1 38) 38
    (tabFq1 39) (tabFq1 38) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 38) ((widFq1).getD 39 0) ((rowsFq1).getD 39 0)
      ((widFq1).getD 38 0) ((rowsFq1).getD 38 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq1_39 : dateOK (2 ^ 32) (ppFFq1 39) (aFFq1 39) (bFFq1 39) (GFFq1 39) 39
    (tabFq1 40) (tabFq1 39) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq1 39) ((widFq1).getD 40 0) ((rowsFq1).getD 40 0)
      ((widFq1).getD 39 0) ((rowsFq1).getD 39 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

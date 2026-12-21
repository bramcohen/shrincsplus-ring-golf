import Uniform2754HighSourceOrderedEventSpecialDataFq29
/-!
Per-date checks of the shared table Fq29, dates 10..14 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq29_10 : dateOK (2 ^ 32) (ppFFq29 10) (aFFq29 10) (bFFq29 10) (GFFq29 10) 10
    (tabFq29 11) (tabFq29 10) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 10) ((widFq29).getD 11 0) ((rowsFq29).getD 11 0)
      ((widFq29).getD 10 0) ((rowsFq29).getD 10 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_11 : dateOK (2 ^ 32) (ppFFq29 11) (aFFq29 11) (bFFq29 11) (GFFq29 11) 11
    (tabFq29 12) (tabFq29 11) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 11) ((widFq29).getD 12 0) ((rowsFq29).getD 12 0)
      ((widFq29).getD 11 0) ((rowsFq29).getD 11 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_12 : dateOK (2 ^ 32) (ppFFq29 12) (aFFq29 12) (bFFq29 12) (GFFq29 12) 12
    (tabFq29 13) (tabFq29 12) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 12) ((widFq29).getD 13 0) ((rowsFq29).getD 13 0)
      ((widFq29).getD 12 0) ((rowsFq29).getD 12 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_13 : dateOK (2 ^ 32) (ppFFq29 13) (aFFq29 13) (bFFq29 13) (GFFq29 13) 13
    (tabFq29 14) (tabFq29 13) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 13) ((widFq29).getD 14 0) ((rowsFq29).getD 14 0)
      ((widFq29).getD 13 0) ((rowsFq29).getD 13 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_14 : dateOK (2 ^ 32) (ppFFq29 14) (aFFq29 14) (bFFq29 14) (GFFq29 14) 14
    (tabFq29 15) (tabFq29 14) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 14) ((widFq29).getD 15 0) ((rowsFq29).getD 15 0)
      ((widFq29).getD 14 0) ((rowsFq29).getD 14 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

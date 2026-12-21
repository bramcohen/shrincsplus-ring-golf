import Uniform2754HighSourceOrderedEventSpecialDataFq29
/-!
Per-date checks of the shared table Fq29, dates 25..29 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq29_25 : dateOK (2 ^ 32) (ppFFq29 25) (aFFq29 25) (bFFq29 25) (GFFq29 25) 25
    (tabFq29 26) (tabFq29 25) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 25) ((widFq29).getD 26 0) ((rowsFq29).getD 26 0)
      ((widFq29).getD 25 0) ((rowsFq29).getD 25 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_26 : dateOK (2 ^ 32) (ppFFq29 26) (aFFq29 26) (bFFq29 26) (GFFq29 26) 26
    (tabFq29 27) (tabFq29 26) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 26) ((widFq29).getD 27 0) ((rowsFq29).getD 27 0)
      ((widFq29).getD 26 0) ((rowsFq29).getD 26 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_27 : dateOK (2 ^ 32) (ppFFq29 27) (aFFq29 27) (bFFq29 27) (GFFq29 27) 27
    (tabFq29 28) (tabFq29 27) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 27) ((widFq29).getD 28 0) ((rowsFq29).getD 28 0)
      ((widFq29).getD 27 0) ((rowsFq29).getD 27 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_28 : dateOK (2 ^ 32) (ppFFq29 28) (aFFq29 28) (bFFq29 28) (GFFq29 28) 28
    (tabFq29 29) (tabFq29 28) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 28) ((widFq29).getD 29 0) ((rowsFq29).getD 29 0)
      ((widFq29).getD 28 0) ((rowsFq29).getD 28 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_29 : dateOK (2 ^ 32) (ppFFq29 29) (aFFq29 29) (bFFq29 29) (GFFq29 29) 29
    (tabFq29 30) (tabFq29 29) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 29) ((widFq29).getD 30 0) ((rowsFq29).getD 30 0)
      ((widFq29).getD 29 0) ((rowsFq29).getD 29 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

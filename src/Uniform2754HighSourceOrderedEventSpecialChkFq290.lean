import Uniform2754HighSourceOrderedEventSpecialDataFq29
/-!
Per-date checks of the shared table Fq29, dates 0..4 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq29_0 : dateOK (2 ^ 32) (ppFFq29 0) (aFFq29 0) (bFFq29 0) (GFFq29 0) 0
    (tabFq29 1) (tabFq29 0) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 0) ((widFq29).getD 1 0) ((rowsFq29).getD 1 0)
      ((widFq29).getD 0 0) ((rowsFq29).getD 0 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_1 : dateOK (2 ^ 32) (ppFFq29 1) (aFFq29 1) (bFFq29 1) (GFFq29 1) 1
    (tabFq29 2) (tabFq29 1) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 1) ((widFq29).getD 2 0) ((rowsFq29).getD 2 0)
      ((widFq29).getD 1 0) ((rowsFq29).getD 1 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_2 : dateOK (2 ^ 32) (ppFFq29 2) (aFFq29 2) (bFFq29 2) (GFFq29 2) 2
    (tabFq29 3) (tabFq29 2) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 2) ((widFq29).getD 3 0) ((rowsFq29).getD 3 0)
      ((widFq29).getD 2 0) ((rowsFq29).getD 2 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_3 : dateOK (2 ^ 32) (ppFFq29 3) (aFFq29 3) (bFFq29 3) (GFFq29 3) 3
    (tabFq29 4) (tabFq29 3) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 3) ((widFq29).getD 4 0) ((rowsFq29).getD 4 0)
      ((widFq29).getD 3 0) ((rowsFq29).getD 3 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_4 : dateOK (2 ^ 32) (ppFFq29 4) (aFFq29 4) (bFFq29 4) (GFFq29 4) 4
    (tabFq29 5) (tabFq29 4) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 4) ((widFq29).getD 5 0) ((rowsFq29).getD 5 0)
      ((widFq29).getD 4 0) ((rowsFq29).getD 4 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

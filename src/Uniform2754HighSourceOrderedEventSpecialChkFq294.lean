import Uniform2754HighSourceOrderedEventSpecialDataFq29
/-!
Per-date checks of the shared table Fq29, dates 20..24 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq29_20 : dateOK (2 ^ 32) (ppFFq29 20) (aFFq29 20) (bFFq29 20) (GFFq29 20) 20
    (tabFq29 21) (tabFq29 20) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 20) ((widFq29).getD 21 0) ((rowsFq29).getD 21 0)
      ((widFq29).getD 20 0) ((rowsFq29).getD 20 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_21 : dateOK (2 ^ 32) (ppFFq29 21) (aFFq29 21) (bFFq29 21) (GFFq29 21) 21
    (tabFq29 22) (tabFq29 21) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 21) ((widFq29).getD 22 0) ((rowsFq29).getD 22 0)
      ((widFq29).getD 21 0) ((rowsFq29).getD 21 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_22 : dateOK (2 ^ 32) (ppFFq29 22) (aFFq29 22) (bFFq29 22) (GFFq29 22) 22
    (tabFq29 23) (tabFq29 22) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 22) ((widFq29).getD 23 0) ((rowsFq29).getD 23 0)
      ((widFq29).getD 22 0) ((rowsFq29).getD 22 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_23 : dateOK (2 ^ 32) (ppFFq29 23) (aFFq29 23) (bFFq29 23) (GFFq29 23) 23
    (tabFq29 24) (tabFq29 23) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 23) ((widFq29).getD 24 0) ((rowsFq29).getD 24 0)
      ((widFq29).getD 23 0) ((rowsFq29).getD 23 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_24 : dateOK (2 ^ 32) (ppFFq29 24) (aFFq29 24) (bFFq29 24) (GFFq29 24) 24
    (tabFq29 25) (tabFq29 24) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 24) ((widFq29).getD 25 0) ((rowsFq29).getD 25 0)
      ((widFq29).getD 24 0) ((rowsFq29).getD 24 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

import Uniform2754HighSourceOrderedEventSpecialDataFq29
/-!
Per-date checks of the shared table Fq29, dates 5..9 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq29_5 : dateOK (2 ^ 32) (ppFFq29 5) (aFFq29 5) (bFFq29 5) (GFFq29 5) 5
    (tabFq29 6) (tabFq29 5) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 5) ((widFq29).getD 6 0) ((rowsFq29).getD 6 0)
      ((widFq29).getD 5 0) ((rowsFq29).getD 5 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_6 : dateOK (2 ^ 32) (ppFFq29 6) (aFFq29 6) (bFFq29 6) (GFFq29 6) 6
    (tabFq29 7) (tabFq29 6) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 6) ((widFq29).getD 7 0) ((rowsFq29).getD 7 0)
      ((widFq29).getD 6 0) ((rowsFq29).getD 6 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_7 : dateOK (2 ^ 32) (ppFFq29 7) (aFFq29 7) (bFFq29 7) (GFFq29 7) 7
    (tabFq29 8) (tabFq29 7) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 7) ((widFq29).getD 8 0) ((rowsFq29).getD 8 0)
      ((widFq29).getD 7 0) ((rowsFq29).getD 7 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_8 : dateOK (2 ^ 32) (ppFFq29 8) (aFFq29 8) (bFFq29 8) (GFFq29 8) 8
    (tabFq29 9) (tabFq29 8) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 8) ((widFq29).getD 9 0) ((rowsFq29).getD 9 0)
      ((widFq29).getD 8 0) ((rowsFq29).getD 8 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_9 : dateOK (2 ^ 32) (ppFFq29 9) (aFFq29 9) (bFFq29 9) (GFFq29 9) 9
    (tabFq29 10) (tabFq29 9) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 9) ((widFq29).getD 10 0) ((rowsFq29).getD 10 0)
      ((widFq29).getD 9 0) ((rowsFq29).getD 9 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

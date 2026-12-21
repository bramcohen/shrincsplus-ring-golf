import Uniform2754HighSourceOrderedEventSpecialDataFq29
/-!
Per-date checks of the shared table Fq29, dates 15..19 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq29_15 : dateOK (2 ^ 32) (ppFFq29 15) (aFFq29 15) (bFFq29 15) (GFFq29 15) 15
    (tabFq29 16) (tabFq29 15) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 15) ((widFq29).getD 16 0) ((rowsFq29).getD 16 0)
      ((widFq29).getD 15 0) ((rowsFq29).getD 15 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_16 : dateOK (2 ^ 32) (ppFFq29 16) (aFFq29 16) (bFFq29 16) (GFFq29 16) 16
    (tabFq29 17) (tabFq29 16) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 16) ((widFq29).getD 17 0) ((rowsFq29).getD 17 0)
      ((widFq29).getD 16 0) ((rowsFq29).getD 16 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_17 : dateOK (2 ^ 32) (ppFFq29 17) (aFFq29 17) (bFFq29 17) (GFFq29 17) 17
    (tabFq29 18) (tabFq29 17) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 17) ((widFq29).getD 18 0) ((rowsFq29).getD 18 0)
      ((widFq29).getD 17 0) ((rowsFq29).getD 17 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_18 : dateOK (2 ^ 32) (ppFFq29 18) (aFFq29 18) (bFFq29 18) (GFFq29 18) 18
    (tabFq29 19) (tabFq29 18) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 18) ((widFq29).getD 19 0) ((rowsFq29).getD 19 0)
      ((widFq29).getD 18 0) ((rowsFq29).getD 18 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_19 : dateOK (2 ^ 32) (ppFFq29 19) (aFFq29 19) (bFFq29 19) (GFFq29 19) 19
    (tabFq29 20) (tabFq29 19) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 19) ((widFq29).getD 20 0) ((rowsFq29).getD 20 0)
      ((widFq29).getD 19 0) ((rowsFq29).getD 19 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

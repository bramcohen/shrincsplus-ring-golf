import Uniform2754HighSourceOrderedEventSpecialDataFq29
/-!
Per-date checks of the shared table Fq29, dates 30..34 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq29_30 : dateOK (2 ^ 32) (ppFFq29 30) (aFFq29 30) (bFFq29 30) (GFFq29 30) 30
    (tabFq29 31) (tabFq29 30) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 30) ((widFq29).getD 31 0) ((rowsFq29).getD 31 0)
      ((widFq29).getD 30 0) ((rowsFq29).getD 30 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_31 : dateOK (2 ^ 32) (ppFFq29 31) (aFFq29 31) (bFFq29 31) (GFFq29 31) 31
    (tabFq29 32) (tabFq29 31) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 31) ((widFq29).getD 32 0) ((rowsFq29).getD 32 0)
      ((widFq29).getD 31 0) ((rowsFq29).getD 31 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_32 : dateOK (2 ^ 32) (ppFFq29 32) (aFFq29 32) (bFFq29 32) (GFFq29 32) 32
    (tabFq29 33) (tabFq29 32) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 32) ((widFq29).getD 33 0) ((rowsFq29).getD 33 0)
      ((widFq29).getD 32 0) ((rowsFq29).getD 32 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_33 : dateOK (2 ^ 32) (ppFFq29 33) (aFFq29 33) (bFFq29 33) (GFFq29 33) 33
    (tabFq29 34) (tabFq29 33) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 33) ((widFq29).getD 34 0) ((rowsFq29).getD 34 0)
      ((widFq29).getD 33 0) ((rowsFq29).getD 33 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_34 : dateOK (2 ^ 32) (ppFFq29 34) (aFFq29 34) (bFFq29 34) (GFFq29 34) 34
    (tabFq29 35) (tabFq29 34) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 34) ((widFq29).getD 35 0) ((rowsFq29).getD 35 0)
      ((widFq29).getD 34 0) ((rowsFq29).getD 34 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

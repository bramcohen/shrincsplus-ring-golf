import Uniform2754HighSourceOrderedEventSpecialDataFq29
/-!
Per-date checks of the shared table Fq29, dates 35..39 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq29_35 : dateOK (2 ^ 32) (ppFFq29 35) (aFFq29 35) (bFFq29 35) (GFFq29 35) 35
    (tabFq29 36) (tabFq29 35) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 35) ((widFq29).getD 36 0) ((rowsFq29).getD 36 0)
      ((widFq29).getD 35 0) ((rowsFq29).getD 35 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_36 : dateOK (2 ^ 32) (ppFFq29 36) (aFFq29 36) (bFFq29 36) (GFFq29 36) 36
    (tabFq29 37) (tabFq29 36) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 36) ((widFq29).getD 37 0) ((rowsFq29).getD 37 0)
      ((widFq29).getD 36 0) ((rowsFq29).getD 36 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_37 : dateOK (2 ^ 32) (ppFFq29 37) (aFFq29 37) (bFFq29 37) (GFFq29 37) 37
    (tabFq29 38) (tabFq29 37) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 37) ((widFq29).getD 38 0) ((rowsFq29).getD 38 0)
      ((widFq29).getD 37 0) ((rowsFq29).getD 37 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_38 : dateOK (2 ^ 32) (ppFFq29 38) (aFFq29 38) (bFFq29 38) (GFFq29 38) 38
    (tabFq29 39) (tabFq29 38) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 38) ((widFq29).getD 39 0) ((rowsFq29).getD 39 0)
      ((widFq29).getD 38 0) ((rowsFq29).getD 38 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_39 : dateOK (2 ^ 32) (ppFFq29 39) (aFFq29 39) (bFFq29 39) (GFFq29 39) 39
    (tabFq29 40) (tabFq29 39) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 39) ((widFq29).getD 40 0) ((rowsFq29).getD 40 0)
      ((widFq29).getD 39 0) ((rowsFq29).getD 39 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

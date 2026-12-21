import Uniform2754HighSourceOrderedEventSpecialDataFq29
/-!
Per-date checks of the shared table Fq29, dates 40..44 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dFq29_40 : dateOK (2 ^ 32) (ppFFq29 40) (aFFq29 40) (bFFq29 40) (GFFq29 40) 40
    (tabFq29 41) (tabFq29 40) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 40) ((widFq29).getD 41 0) ((rowsFq29).getD 41 0)
      ((widFq29).getD 40 0) ((rowsFq29).getD 40 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_41 : dateOK (2 ^ 32) (ppFFq29 41) (aFFq29 41) (bFFq29 41) (GFFq29 41) 41
    (tabFq29 42) (tabFq29 41) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 41) ((widFq29).getD 42 0) ((rowsFq29).getD 42 0)
      ((widFq29).getD 41 0) ((rowsFq29).getD 41 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_42 : dateOK (2 ^ 32) (ppFFq29 42) (aFFq29 42) (bFFq29 42) (GFFq29 42) 42
    (tabFq29 43) (tabFq29 42) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 42) ((widFq29).getD 43 0) ((rowsFq29).getD 43 0)
      ((widFq29).getD 42 0) ((rowsFq29).getD 42 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_43 : dateOK (2 ^ 32) (ppFFq29 43) (aFFq29 43) (bFFq29 43) (GFFq29 43) 43
    (tabFq29 44) (tabFq29 43) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 43) ((widFq29).getD 44 0) ((rowsFq29).getD 44 0)
      ((widFq29).getD 43 0) ((rowsFq29).getD 43 0) (by decide +kernel))
    (by decide +kernel)

theorem dFq29_44 : dateOK (2 ^ 32) (ppFFq29 44) (aFFq29 44) (bFFq29 44) (GFFq29 44) 44
    (tabFq29 45) (tabFq29 44) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFFq29 44) ((widFq29).getD 45 0) ((rowsFq29).getD 45 0)
      ((widFq29).getD 44 0) ((rowsFq29).getD 44 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

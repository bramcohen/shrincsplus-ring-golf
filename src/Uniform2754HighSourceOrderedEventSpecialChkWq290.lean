import Uniform2754HighSourceOrderedEventSpecialDataWq29
/-!
Per-date checks of the shared table Wq29, dates 0..4 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq29_0 : dateOK (2 ^ 32) (ppFWq29 0) (aFWq29 0) (bFWq29 0) (GFWq29 0) 0
    (tabWq29 1) (tabWq29 0) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFWq29 0) ((widWq29).getD 1 0) ((rowsWq29).getD 1 0)
      ((widWq29).getD 0 0) ((rowsWq29).getD 0 0) (by decide +kernel))
    (by decide +kernel)

theorem dWq29_1 : dateOK (2 ^ 32) (ppFWq29 1) (aFWq29 1) (bFWq29 1) (GFWq29 1) 1
    (tabWq29 2) (tabWq29 1) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFWq29 1) ((widWq29).getD 2 0) ((rowsWq29).getD 2 0)
      ((widWq29).getD 1 0) ((rowsWq29).getD 1 0) (by decide +kernel))
    (by decide +kernel)

theorem dWq29_2 : dateOK (2 ^ 32) (ppFWq29 2) (aFWq29 2) (bFWq29 2) (GFWq29 2) 2
    (tabWq29 3) (tabWq29 2) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFWq29 2) ((widWq29).getD 3 0) ((rowsWq29).getD 3 0)
      ((widWq29).getD 2 0) ((rowsWq29).getD 2 0) (by decide +kernel))
    (by decide +kernel)

theorem dWq29_3 : dateOK (2 ^ 32) (ppFWq29 3) (aFWq29 3) (bFWq29 3) (GFWq29 3) 3
    (tabWq29 4) (tabWq29 3) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFWq29 3) ((widWq29).getD 4 0) ((rowsWq29).getD 4 0)
      ((widWq29).getD 3 0) ((rowsWq29).getD 3 0) (by decide +kernel))
    (by decide +kernel)

theorem dWq29_4 : dateOK (2 ^ 32) (ppFWq29 4) (aFWq29 4) (bFWq29 4) (GFWq29 4) 4
    (tabWq29 5) (tabWq29 4) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFWq29 4) ((widWq29).getD 5 0) ((rowsWq29).getD 5 0)
      ((widWq29).getD 4 0) ((rowsWq29).getD 4 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

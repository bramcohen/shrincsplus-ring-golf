import Uniform2754HighSourceOrderedEventSpecialDataWq1
/-!
Per-date checks of the shared table Wq1, dates 0..4 (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem dWq1_0 : dateOK (2 ^ 32) (ppFWq1 0) (aFWq1 0) (bFWq1 0) (GFWq1 0) 0
    (tabWq1 1) (tabWq1 0) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFWq1 0) ((widWq1).getD 1 0) ((rowsWq1).getD 1 0)
      ((widWq1).getD 0 0) ((rowsWq1).getD 0 0) (by decide +kernel))
    (by decide +kernel)

theorem dWq1_1 : dateOK (2 ^ 32) (ppFWq1 1) (aFWq1 1) (bFWq1 1) (GFWq1 1) 1
    (tabWq1 2) (tabWq1 1) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFWq1 1) ((widWq1).getD 2 0) ((rowsWq1).getD 2 0)
      ((widWq1).getD 1 0) ((rowsWq1).getD 1 0) (by decide +kernel))
    (by decide +kernel)

theorem dWq1_2 : dateOK (2 ^ 32) (ppFWq1 2) (aFWq1 2) (bFWq1 2) (GFWq1 2) 2
    (tabWq1 3) (tabWq1 2) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFWq1 2) ((widWq1).getD 3 0) ((rowsWq1).getD 3 0)
      ((widWq1).getD 2 0) ((rowsWq1).getD 2 0) (by decide +kernel))
    (by decide +kernel)

theorem dWq1_3 : dateOK (2 ^ 32) (ppFWq1 3) (aFWq1 3) (bFWq1 3) (GFWq1 3) 3
    (tabWq1 4) (tabWq1 3) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFWq1 3) ((widWq1).getD 4 0) ((rowsWq1).getD 4 0)
      ((widWq1).getD 3 0) ((rowsWq1).getD 3 0) (by decide +kernel))
    (by decide +kernel)

theorem dWq1_4 : dateOK (2 ^ 32) (ppFWq1 4) (aFWq1 4) (bFWq1 4) (GFWq1 4) 4
    (tabWq1 5) (tabWq1 4) :=
  dateOK_of_first _ _ _ _ _ _ _ _
    (packedFirst (2 ^ 32) (ppFWq1 4) ((widWq1).getD 5 0) ((rowsWq1).getD 5 0)
      ((widWq1).getD 4 0) ((rowsWq1).getD 4 0) (by decide +kernel))
    (by decide +kernel)

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

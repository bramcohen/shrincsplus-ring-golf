import ShrinkTrimPanel2752

/-! Shrink2752.md, composition of independently reduced Trim cells. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct
set_option autoImplicit false

variable {x y : Values} {c N : Nat} {a b : List Nat}

theorem cells_append (p : cells x y c a = true) (q : cells x y c b = true) :
    cells x y c (a ++ b) = true := by
  unfold cells at *
  rw [List.all_append, p, q]

theorem ca {x y : Values} {c : Nat} {a b : List Nat}
    (p : cells x y c a = true) (q : cells x y c b = true) :
    cells x y c (a ++ b) = true := cells_append p q

theorem panel_cons (p : row x y c (N+1-c) = true) (q : panel x y N a = true) :
    panel x y N (c :: a) = true := by
  unfold panel at *
  rw [List.all_cons, p, q]

theorem panel_nil (x y : Values) (N : Nat) : panel x y N [] = true := rfl

#print axioms cells_append
#print axioms panel_cons
#print axioms panel_nil
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct

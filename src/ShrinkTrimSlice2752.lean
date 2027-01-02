import ShrinkTrimPanel2752

/-! Shrink2752.md, composition of independently reduced Trim cells. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct
set_option autoImplicit false

variable {x y : Values} {c N : Nat} {a b : List Nat}

theorem cells_append (p : cells x y c a = true) (q : cells x y c b = true) :
    cells x y c (a ++ b) = true := by
  unfold cells at *
  rw [List.all_append, p, q]

theorem panel_cons (p : row x y c (N+1-c) = true) (q : panel x y N a = true) :
    panel x y N (c :: a) = true := by
  unfold panel at *
  rw [List.all_cons, p, q]

theorem panel_nil (x y : Values) (N : Nat) : panel x y N [] = true := rfl

theorem range_append_range' (a k : Nat) : List.range a ++ List.range' a k = List.range (a + k) := by
  have h1 := List.range'_append (s := 0) (m := a) (n := k) (step := 1)
  simp only [List.range_eq_range', Nat.zero_add, Nat.one_mul] at h1 ⊢
  exact h1

theorem ck {m : Nat} (k : Nat) (p : cells x y c (List.range m) = true)
    (q : cells x y c (List.range' m k) = true := by decide +kernel) :
    cells x y c (List.range (m + k)) = true := by
  rw [← range_append_range']; exact cells_append p q

theorem c0 (x y : Values) (c : Nat) : cells x y c (List.range 0) = true := rfl

theorem c8 {m : Nat} (p : cells x y c (List.range m) = true)
    (q1 : cells x y c (List.range' m 4) = true := by decide +kernel)
    (q2 : cells x y c (List.range' (m + 4) 4) = true := by decide +kernel) :
    cells x y c (List.range (m + 8)) = true :=
  ck 4 (ck 4 p q1) q2

theorem c16 {m : Nat} (p : cells x y c (List.range m) = true)
    (q1 : cells x y c (List.range' m 4) = true := by decide +kernel)
    (q2 : cells x y c (List.range' (m + 4) 4) = true := by decide +kernel)
    (q3 : cells x y c (List.range' (m + 8) 4) = true := by decide +kernel)
    (q4 : cells x y c (List.range' (m + 12) 4) = true := by decide +kernel) :
    cells x y c (List.range (m + 16)) = true :=
  c8 (c8 p q1 q2) q3 q4

#print axioms cells_append
#print axioms panel_cons
#print axioms panel_nil
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct

namespace Alias29.PairLite.Tape.P1.MaskAudit

def row (A B : Nat → Nat → Nat → Nat) (x : Nat) : Bool :=
  (List.range 9).all fun y =>
    (List.range 9).all fun z => decide (A x y z = B x y z)

theorem nine (P : Nat → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (x : Nat) (hx : x < 9) : P x := by
  have h : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by omega
  rcases h with h|h|h|h|h|h|h|h|h <;> subst x <;> assumption
#print axioms nine

theorem total {A B : Nat → Nat → Nat → Nat}
    (box : ∀ x, x < 9 → row A B x = true)
    (ha : ∀ x y z, ¬ (x < 9 ∧ y < 9 ∧ z < 9) → A x y z = 0)
    (hx : ∀ t y z, B (t+9) y z = 0)
    (hy : ∀ x, x < 9 → ∀ t z, B x (t+9) z = 0)
    (hz : ∀ x, x < 9 → ∀ y, y < 9 → ∀ t, B x y (t+9) = 0) : A = B := by
  funext x y z
  by_cases a : x < 9
  · by_cases b : y < 9
    · by_cases c : z < 9
      · have h := List.all_eq_true.mp (box x a) y (List.mem_range.mpr b)
        exact of_decide_eq_true (List.all_eq_true.mp h z (List.mem_range.mpr c))
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt c)
      rw [ha _ _ _ (by omega), hz x a y b t]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt b)
    rw [ha _ _ _ (by omega), hy x a t z]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt a)
  rw [ha _ _ _ (by omega), hx t y z]
#print axioms total

end Alias29.PairLite.Tape.P1.MaskAudit

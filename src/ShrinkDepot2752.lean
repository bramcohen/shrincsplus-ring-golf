namespace ShrinkDepot2752
set_option autoImplicit false
def shelfPage (n : Nat) {α : Type} (f : Nat → α) := (List.range (n+1)).map f

theorem shelfPage_eq {n : Nat} {α : Type} {f g : Nat → α}
    (h : ∀ j ≤ n, f j = g j) : shelfPage n f = shelfPage n g := by
  apply List.map_congr_left
  intro j hj
  exact h j (Nat.le_of_lt_succ (List.mem_range.mp hj))

theorem shelfPage_read {n : Nat} {α : Type} {f g : Nat → α}
    (h : ∀ j ≤ n, f j = g j) (j : Nat) (a : α) :
    (shelfPage n f)[j]?.getD a = (shelfPage n g)[j]?.getD a := by
  rw [shelfPage_eq h]

#print axioms shelfPage_eq
#print axioms shelfPage_read
end ShrinkDepot2752

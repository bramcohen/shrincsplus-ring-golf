namespace HighRange
theorem read_range (N : Nat) (f : Nat → Nat) (hz : ∀ t, f (t+N) = 0) :
    (fun i : Nat => ((List.range N).map f)[i]?.getD 0) = f := by
  funext i
  by_cases h : i < N
  · rw [List.getElem?_eq_getElem (by simpa using h), List.getElem_map, List.getElem_range]
    rfl
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt h)
    exact (hz t).symm
#print axioms read_range
end HighRange

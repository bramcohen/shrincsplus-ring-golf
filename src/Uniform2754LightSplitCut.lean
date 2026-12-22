import Uniform2754LightSplitDomain

/-! UNTESTED. `splitDot` reads its function only at the entries of the list: it is independent of the lane values outside the live entries, and
pointwise bounds on those entries alone transfer. -/
namespace Uniform2754.LightPriceDigits

/-- UNTESTED. `splitDot` is independent of the function outside the entry indices. -/
theorem splitDot_congr (f g : Nat → Nat) (l : List (Nat × Nat)) (h : ∀ e v, (e, v) ∈ l → f e = g e) :
    splitDot f l = splitDot g l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨e, v⟩ := hd
    simp only [splitDot]
    rw [ih (fun e' v' hm => h e' v' (List.mem_cons_of_mem _ hm)), h e v (List.mem_cons_self ..)]

/-- UNTESTED. Pointwise bounds on the live entries alone give the `splitDot` bound. -/
theorem splitDot_le (f g : Nat → Nat) (l : List (Nat × Nat)) (h : ∀ e v, (e, v) ∈ l → f e ≤ g e) :
    splitDot f l ≤ splitDot g l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    obtain ⟨e, v⟩ := hd
    simp only [splitDot]
    exact Nat.add_le_add (ih (fun e' v' hm => h e' v' (List.mem_cons_of_mem _ hm)))
      (Nat.mul_le_mul_left _ (h e v (List.mem_cons_self ..)))

/-- UNTESTED. The same for the entries of `activeSplits T m`: the bound is asked only at indices below `m` with a nonzero count. -/
theorem splitDot_active_le (T f g : Nat → Nat) (m : Nat) (h : ∀ e, e < m → T e ≠ 0 → f e ≤ g e) :
    splitDot f (activeSplits T m) ≤ splitDot g (activeSplits T m) :=
  splitDot_le f g _ (fun e v hm => by
    obtain ⟨h1, h2, _⟩ := (mem_activeSplits T m e v).1 hm
    exact h e h1 h2)

/-- UNTESTED. The active entries version of the congruence. -/
theorem splitDot_active_congr (T f g : Nat → Nat) (m : Nat) (h : ∀ e, e < m → T e ≠ 0 → f e = g e) :
    splitDot f (activeSplits T m) = splitDot g (activeSplits T m) :=
  splitDot_congr f g _ (fun e v hm => by
    obtain ⟨h1, h2, _⟩ := (mem_activeSplits T m e v).1 hm
    exact h e h1 h2)

#print axioms splitDot_congr
#print axioms splitDot_active_le
#print axioms splitDot_active_congr
end Uniform2754.LightPriceDigits

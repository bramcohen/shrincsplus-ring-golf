import Uniform2754HighSourceOrderedEventOrdRec2
/-!
The recursive root charge of the empty pin set (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.

`Rcrec2_empty` : `Rcrec2 q r F roots a b P N n t ∅` is the product over the dates `t .. t+n-1` of the roots' kid factors with every kid unlabelled:
`∏ s ∈ range n, ∏ x ∈ roots (t+s), ∏ c ∈ kids {x}, (1 + pp q r F (t+s) * Sfix2 .. ∅ (t+s+1) c)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem Rcrec2_empty (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (P : Finset Pin)
    (N n : ℕ) : ∀ t : ℕ, Rcrec2 q r F roots a b P N n t ∅ =
      ∏ s ∈ Finset.range n, ∏ x ∈ roots (t + s), ∏ c ∈ kids {x},
        (1 + pp q r F (t + s) * Sfix2 q r F roots a b P N ∅ (t + s + 1) c) := by
  induction n with
  | zero => intro t; simp [Rcrec2]
  | succ n ih =>
    intro t
    have hspl : SplitsR (roots t) ∅ (fun _ : Site => (∅ : Finset Pin)) :=
      ⟨fun _ _ => rfl, fun _ _ _ _ _ => Finset.disjoint_empty_left _, by ext; simp⟩
    rw [Rcrec2]
    simp only [Finset.powerset_empty, Finset.sum_singleton, Fintype.piFinset_singleton,
      Finset.filter_singleton, hspl, if_true, Finset.sdiff_empty]
    rw [ih (t + 1), Finset.prod_range_succ', mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun s _ => ?_
      rw [show t + 1 + s = t + (s + 1) by omega]

/-- One step of the empty charge. -/
theorem Rcrec2_empty_succ (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ)
    (P : Finset Pin) (N n t : ℕ) :
    Rcrec2 q r F roots a b P N (n + 1) t ∅ =
      (∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * Sfix2 q r F roots a b P N ∅ (t + 1) c)) *
        Rcrec2 q r F roots a b P N n (t + 1) ∅ := by
  rw [Rcrec2_empty q r F roots a b P N (n + 1) t, Rcrec2_empty q r F roots a b P N n (t + 1),
    Finset.prod_range_succ']
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [show t + 1 + s = t + (s + 1) by omega]

#print axioms Rcrec2_empty
#print axioms Rcrec2_empty_succ
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

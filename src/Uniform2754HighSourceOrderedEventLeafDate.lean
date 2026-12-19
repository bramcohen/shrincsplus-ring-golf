import Uniform2754HighSourceOrderedEventKernel
/-!
The per-helper leaf for a set of cells of one date (rabatelr-1, CH47).  No `sorry`.  Additive.

`leaf_of_unique` : for a witness relation `W` and a finite set `S` of cells, all of date `u`, such that no
ticket witnesses two distinct cells of `S`,

  P(H i and y witnesses every cell of S) <= P(H i) * prod_{c in S} r (date c)

follows from the one-cell bound `P(H i and W c) <= P(H i) * r u` and `r u >= 0`.
When `|S| = 0` both sides are `P(H i)`; when `|S| = 1` it is the one-cell bound; when `|S| >= 2` the event is
empty.  The set recursion `setrecR` only prices sets of this shape (see `...LeafDate.md`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem leaf_of_unique {A C : Type} [Fintype A] (H : A → Prop) (W : C → A → Prop)
    (date : C → ℕ) (r : ℕ → ℚ) (u : ℕ) (hr : 0 ≤ r u) (S : Finset C)
    (hdate : ∀ c ∈ S, date c = u)
    (huniq : ∀ y, ∀ c ∈ S, ∀ c' ∈ S, W c y → W c' y → c = c')
    (hone : ∀ c ∈ S, probability (fun y => H y ∧ W c y) ≤ probability H * r u) :
    probability (fun y => H y ∧ ∀ c ∈ S, W c y) ≤ probability H * ∏ c ∈ S, r (date c) := by
  rcases Nat.lt_or_ge 1 S.card with h2 | h1
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    rw [prob_zero _ fun y hy => hab (huniq y a ha b hb (hy.2 a ha) (hy.2 b hb))]
    exact mul_nonneg (probNN _) (Finset.prod_nonneg fun c hc => by rw [hdate c hc]; exact hr)
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1'
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty, mul_one]
      exact le_of_eq (prob_congr fun y => by simp)
    · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h1'
      rw [Finset.prod_singleton, hdate c (Finset.mem_singleton_self c)]
      refine le_trans (le_of_eq (prob_congr fun y => ?_)) (hone c (Finset.mem_singleton_self c))
      simp

#print axioms leaf_of_unique
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

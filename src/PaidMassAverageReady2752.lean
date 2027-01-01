import Uniform2754TransportBottomDriverProbe

open Finset Fintype
open Uniform2754.Menu Uniform2754.Menu.Transport Uniform2754.Menu.Transport.Probe
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 550

theorem Ready2752.PaidMassAverage.checked
  {D : Type} [Fintype D] [DecidableEq D]
    (E : D → Finset Label) (small : ∀ j, (E j).card ≤ 24)
    (p : (D → Label) → D → Label → ℚ)
    (pos : ∀ x ∈ box E, ∀ j a, 0 ≤ p x j a)
    (move : ∀ x ∈ box E, ∀ j u, u ∈ allowed E j →
      p x j (x j) ≤ p (Function.update x j u) j (x j)) :
    (∑ x ∈ box E, weight E x * ∑ j, p x j (x j)) ≤
      (∑ y ∈ box E, weight E y * ∑ j, ∑ a, p y j a) * ceiling := by
  have hc : 0 ≤ ceiling := div_nonneg exact_limits.1 (sub_pos.mpr exact_limits.2.1).le
  have step : ∀ j : D,
      (∑ x ∈ box E, weight E x * p x j (x j)) ≤
        (∑ y ∈ box E, weight E y * ∑ a, p y j a) * ceiling := by
    intro j
    have h1 : (∑ x ∈ box E, weight E x * p x j (x j)) =
        ∑ x ∈ box E, ∑ u ∈ allowed E j, weight E x * atom E j u * p x j (x j) := by
      refine sum_congr rfl (fun x _ => ?_)
      rw [← sum_mul, ← mul_sum, sum_atom E small j, mul_one]
    have h2 : (∑ x ∈ box E, ∑ u ∈ allowed E j, weight E x * atom E j u * p x j (x j)) ≤
        ∑ x ∈ box E, ∑ u ∈ allowed E j,
          weight E (Function.update x j u) * ceiling * p (Function.update x j u) j (x j) := by
      refine sum_le_sum (fun x hx => sum_le_sum (fun u hu => ?_))
      rw [transfer E x j u]
      have hw : 0 ≤ weight E (Function.update x j u) := positive E small _
      have hac : atom E j (x j) ≤ ceiling := (limits E small j (x j)).2
      have hp1 : 0 ≤ p x j (x j) := pos x hx j (x j)
      have hp2 : p x j (x j) ≤ p (Function.update x j u) j (x j) := move x hx j u hu
      have hmul1 : weight E (Function.update x j u) * atom E j (x j) ≤
          weight E (Function.update x j u) * ceiling :=
        mul_le_mul_of_nonneg_left hac hw
      have hmul2 : 0 ≤ weight E (Function.update x j u) * ceiling :=
        mul_nonneg hw hc
      exact (mul_le_mul_of_nonneg_right hmul1 hp1).trans (mul_le_mul_of_nonneg_left hp2 hmul2)
    have h3 : (∑ x ∈ box E, ∑ u ∈ allowed E j,
          weight E (Function.update x j u) * ceiling * p (Function.update x j u) j (x j)) =
        ∑ y ∈ box E, ∑ a ∈ allowed E j, weight E y * ceiling * p y j a := by
      let S : Finset (Σ _ : D → Label, Label) := (box E).sigma (fun _ => allowed E j)
      have lhs_eq : (∑ q ∈ S,
            weight E (Function.update q.1 j q.2) * ceiling * p (Function.update q.1 j q.2) j (q.1 j)) =
          ∑ x ∈ box E, ∑ u ∈ allowed E j,
            weight E (Function.update x j u) * ceiling * p (Function.update x j u) j (x j) :=
        sum_sigma
      have rhs_eq : (∑ q ∈ S, weight E q.1 * ceiling * p q.1 j q.2) =
          ∑ y ∈ box E, ∑ a ∈ allowed E j, weight E y * ceiling * p y j a :=
        sum_sigma
      rw [← lhs_eq, ← rhs_eq]
      refine sum_bij (fun (q : Σ _ : D → Label, Label) _ =>
          (⟨Function.update q.1 j q.2, q.1 j⟩ : Σ _ : D → Label, Label))
        ?_ ?_ ?_ ?_
      · intro ⟨x, u⟩ hxu
        rw [mem_sigma] at hxu ⊢
        refine ⟨?_, mem_piFinset.mp hxu.1 j⟩
        rw [box, mem_piFinset]
        intro k
        by_cases hk : k = j
        · rw [hk, Function.update_self]
          exact hxu.2
        · rw [Function.update_of_ne hk]
          exact mem_piFinset.mp hxu.1 k
      · intro ⟨x₁, u₁⟩ _ ⟨x₂, u₂⟩ _ h
        have hf : Function.update x₁ j u₁ = Function.update x₂ j u₂ := congrArg Sigma.fst h
        have hj : x₁ j = x₂ j := congrArg Sigma.snd h
        have hu : u₁ = u₂ := by
          have := congrFun hf j
          simpa only [Function.update_self] using this
        have hx : x₁ = x₂ := by
          funext k
          by_cases hk : k = j
          · rw [hk, hj]
          · have := congrFun hf k
            simpa only [Function.update_of_ne hk] using this
        subst hx
        subst hu
        rfl
      · intro ⟨y, a⟩ hya
        rw [mem_sigma] at hya
        refine ⟨⟨Function.update y j a, y j⟩, ?_, ?_⟩
        · rw [mem_sigma]
          refine ⟨?_, mem_piFinset.mp hya.1 j⟩
          rw [box, mem_piFinset]
          intro k
          by_cases hk : k = j
          · rw [hk, Function.update_self]
            exact hya.2
          · rw [Function.update_of_ne hk]
            exact mem_piFinset.mp hya.1 k
        · dsimp only
          have hupd : Function.update (Function.update y j a) j (y j) = y := by
            funext k
            by_cases hk : k = j
            · rw [hk, Function.update_self]
            · rw [Function.update_of_ne hk, Function.update_of_ne hk]
          have hval : Function.update y j a j = a := Function.update_self j a y
          rw [hupd, hval]
      · intro ⟨x, u⟩ _
        rfl
    have h4 : (∑ y ∈ box E, ∑ a ∈ allowed E j, weight E y * ceiling * p y j a) ≤
        (∑ y ∈ box E, weight E y * ∑ a, p y j a) * ceiling := by
      rw [sum_mul]
      refine sum_le_sum (fun y hy => ?_)
      rw [← mul_sum, mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ hc
      refine mul_le_mul_of_nonneg_left ?_ (positive E small y)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => pos y hy j a)
    exact h1.le.trans (h2.trans (h3.le.trans h4))
  calc
    (∑ x ∈ box E, weight E x * ∑ j, p x j (x j))
        = ∑ j, ∑ x ∈ box E, weight E x * p x j (x j) := by
          simp_rw [mul_sum]
          exact sum_comm
    _ ≤ ∑ j, (∑ y ∈ box E, weight E y * ∑ a, p y j a) * ceiling :=
          sum_le_sum (fun j _ => step j)
    _ = (∑ y ∈ box E, weight E y * ∑ j, ∑ a, p y j a) * ceiling := by
          rw [← sum_mul, sum_comm]
          congr 1
          refine sum_congr rfl (fun y _ => ?_)
          rw [← mul_sum]

#print axioms Ready2752.PaidMassAverage.checked

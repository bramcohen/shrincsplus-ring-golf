import Uniform2752PlayerPathReal

/-! Each projected place can use a different partition of the grid.
Count the common exception once and sum the conditional bounds only
over places admitting a witness. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2000

variable {Z P : Type} [Fintype Z] [Fintype P]

theorem across {T : Type} [Fintype T] [DecidableEq T] (proj : Z → T) (cost pay : Z → ℚ)
    (bound : ∀ t, let s := univ.filter (fun z => proj z = t)
      (∑ z ∈ s, cost z) ≤ ∑ z ∈ s, pay z) :
    (∑ z, cost z) ≤ ∑ z, pay z := by
  rw [← sum_fiberwise (s := univ) (g := proj) (f := cost),
      ← sum_fiberwise (s := univ) (g := proj) (f := pay)]
  exact sum_le_sum fun t _ => bound t

theorem issue_total {T : P → Type} [∀ p, Fintype (T p)] [∀ p, DecidableEq (T p)]
    (proj : ∀ p, Z → T p) (witness : ∀ p, T p → Prop)
    (I bad : Z → Prop) (hit : P → Z → Prop)
    (cover : ∀ z, I z → bad z ∨ ∃ p, hit p z)
    (rare : (∑ z, ind (bad z)) ≤ (Fintype.card Z : ℚ) / 2^1500)
    (risk : ∀ p t, let s := univ.filter (fun z => proj p z = t)
      (∑ z ∈ s, ind (hit p z)) ≤
        s.card * (119808 * Short2755.Windows.floorQ * ind (witness p t))) :
    (∑ z, ind (I z)) ≤ (Fintype.card Z : ℚ) / 2^1500 +
      119808 * Short2755.Windows.floorQ * ∑ z, ∑ p, ind (witness p (proj p z)) := by
  have pw (z : Z) : ind (I z) ≤ ind (bad z) + ∑ p, ind (hit p z) := by
    have nn := sum_nonneg (s := univ) (fun p _ => ind_nn (hit p z))
    by_cases h : I z
    · rcases cover z h with a | ⟨p,a⟩
      · simpa only [ind, if_pos h, if_pos a] using
          (le_add_of_nonneg_right nn : ind (bad z) ≤ ind (bad z) + ∑ p, ind (hit p z))
      · have le := single_le_sum (f := fun p => ind (hit p z))
          (fun p _ => ind_nn _) (mem_univ p)
        exact (show ind (I z) = ind (hit p z) by simp [ind,h,a]).trans_le
          (le.trans (le_add_of_nonneg_left (ind_nn _)))
    · rw [show ind (I z) = 0 by simp [ind,h]]
      exact add_nonneg (ind_nn _) nn
  have atPlace (p : P) : (∑ z, ind (hit p z)) ≤
      ∑ z, 119808 * Short2755.Windows.floorQ * ind (witness p (proj p z)) := by
    apply across (proj p)
    intro t
    dsimp only
    refine (risk p t).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun z hz => ?_
    rw [(mem_filter.mp hz).2]
  refine le_trans (sum_le_sum (s := univ) (fun z _ => pw z)) ?_
  rw [sum_add_distrib]
  apply add_le_add rare
  simp only [mul_sum]
  rw [sum_comm, sum_comm (f := fun z p =>
    119808 * Short2755.Windows.floorQ * ind (witness p (proj p z)))]
  exact sum_le_sum fun p _ => atPlace p

theorem linked_total {T : Type} [Fintype T] [DecidableEq T] (proj : Z → T) (L : Z → Prop) (N : ℕ)
    (bound : ∀ t, let s := univ.filter (fun z => proj z = t)
      (∑ z ∈ s, ind (L z)) ≤ s.card * (6 * N * Short2755.Windows.floorQ^2)) :
    (∑ z, ind (L z)) ≤ (Fintype.card Z : ℚ) * (6 * N * Short2755.Windows.floorQ^2) := by
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply across proj
  intro t
  dsimp only
  rw [sum_const, nsmul_eq_mul]
  exact bound t

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population

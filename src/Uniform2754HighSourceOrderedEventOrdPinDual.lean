import Uniform2754HighSourceOrderedEventOrdForestMass

/-! Move the one-pin continuation back through the forward site masses. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset ForestMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

variable {R : ℕ → Finset Site} {E : Field}

theorem reverse_edges (M v : Site → ℝ) :
    ∑ x, M x * ∑ c ∈ kids {x}, v c = ∑ c, ForestMass.incoming M c * v c := by
  have hk (x : Site) : kids {x} = univ.filter (fun c => x ∈ parents c) := by
    ext c
    simp [mem_kids,parents,Bool.exists_bool]
  simp only [hk,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [ForestMass.incoming,sum_mul,← sum_filter]
  simp

theorem root_edges (hR : ∀ a, R a = ∅ ∨ ∃ y, R a = {y}) (v : Site → ℝ) (t : ℕ) :
    ∑ x ∈ R t, ∑ c ∈ kids {x}, v c = ∑ c, ForestMass.source R t c * v c := by
  have h : (∑ c, ForestMass.source R t c * v c) = ∑ c ∈ kids (R t), v c := by
    simp only [ForestMass.source,ite_mul,zero_mul,one_mul,← sum_filter]
    simp
  rw [h]
  rcases hR t with he|⟨x,hx⟩
  · have hk : kids (∅ : Finset Site) = ∅ := by ext c; simp [mem_kids]
    rw [he,hk,sum_empty,sum_empty]
  · rw [hx,sum_singleton]

theorem dual_step (hR : ∀ a, R a = ∅ ∨ ∃ y, R a = {y}) (he : ∀ s z, 0 ≤ E s z)
    (t : ℕ) (U V : Site → ℝ) (h : ∀ x, U x ≤ ∑ c ∈ kids {x}, E t c * V c) :
    (∑ x, mass R E t x * U x) + ∑ x ∈ R t, U x ≤
      ∑ c, mass R E (t+1) c * V c := by
  apply (add_le_add (sum_le_sum (s := univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (h x) (mass_nonneg (roots := R) he t x)))
    (sum_le_sum (s := R t) (fun x _ => h x))).trans
  rw [reverse_edges,root_edges hR,← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  rw [mass]
  exact le_of_eq (by ring)

theorem forward_bound (hR : ∀ a, R a = ∅ ∨ ∃ y, R a = {y}) (he : ∀ s z, 0 ≤ E s z)
    (U : Field) (n : ℕ)
    (h : ∀ t < n, ∀ x, U t x ≤ ∑ c ∈ kids {x}, E t c * U (t+1) c) :
    ∑ t ∈ range n, ∑ x ∈ R t, U t x ≤ ∑ c, mass R E n c * U n c := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [sum_range_succ]
    exact (add_le_add_left (ih (fun t ht => h t (by omega))) _).trans
      (dual_step hR he n _ _ (h n (by omega)))

#print axioms forward_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow

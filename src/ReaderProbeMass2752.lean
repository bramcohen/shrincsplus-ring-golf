import Uniform2754TransportBottomDriverProbe

/-! Pairwise transport of winning mass. See ProbeMass2752. -/
namespace Uniform2754.Menu.Transport.Probe
open Finset Fintype
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 550

theorem mass_average {D : Type} [Fintype D] [DecidableEq D]
    (E : D → Finset Label) (small : ∀ j, (E j).card ≤ 24)
    (p : (D → Label) → D → Label → ℚ)
    (pos : ∀ x ∈ box E, ∀ j a, 0 ≤ p x j a)
    (move : ∀ x ∈ box E, ∀ j u, u ∈ allowed E j →
      p x j (x j) ≤ p (Function.update x j u) j (x j)) :
    (∑ x ∈ box E, weight E x * ∑ j, p x j (x j)) ≤
      (∑ y ∈ box E, weight E y * ∑ j, ∑ a, p y j a) * ceiling := by
  have hc : 0 ≤ ceiling := div_nonneg exact_limits.1 (sub_pos.mpr exact_limits.2.1).le
  simp only [mul_sum,sum_mul]
  rw [Finset.sum_comm (s := box E),Finset.sum_comm (s := box E)]
  apply sum_le_sum
  intro j _
  let Z := box E ×ˢ allowed E j
  let flipAt (z : (D → Label) × Label) := (Function.update z.1 j z.2,z.1 j)
  have stay (z) (hz : z ∈ Z) : flipAt z ∈ Z := by
    obtain ⟨hx,hu⟩ := mem_product.mp hz
    refine mem_product.mpr ⟨mem_piFinset.mpr ?_,mem_piFinset.mp hx j⟩
    intro i
    change Function.update z.1 j z.2 i ∈ allowed E i
    by_cases eq : i = j
    · rw [eq,Function.update_self]
      exact hu
    rw [Function.update_of_ne eq]
    exact mem_piFinset.mp hx i
  have inv (z) (_ : z ∈ Z) : flipAt (flipAt z) = z := by
    apply Prod.ext
    · funext i
      change Function.update (Function.update z.1 j z.2) j (z.1 j) i = z.1 i
      by_cases eq : i = j
      · rw [eq,Function.update_self]
      rw [Function.update_of_ne eq,Function.update_of_ne eq]
    · exact Function.update_self ..
  let F (z : (D → Label) × Label) := weight E z.1 * atom E j z.2 * p z.1 j (z.1 j)
  let G (z : (D → Label) × Label) := weight E z.1 * p z.1 j z.2 * ceiling
  calc
    _ = ∑ z ∈ Z, F z := by
      unfold Z
      rw [sum_product]
      apply sum_congr rfl
      intro x _
      dsimp only [F]
      rw [← sum_mul,← mul_sum,sum_atom E small,mul_one]
    _ ≤ ∑ z ∈ Z, G (flipAt z) := by
      apply sum_le_sum
      rintro ⟨x,u⟩ hz
      obtain ⟨hx,hu⟩ := mem_product.mp hz
      dsimp only [F,G,flipAt]
      rw [transfer]
      have hy := positive E small (Function.update x j u)
      calc
        _ ≤ weight E (Function.update x j u) * ceiling * p x j (x j) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (limits E small j (x j)).2 hy) (pos x hx j _)
        _ ≤ weight E (Function.update x j u) * ceiling *
            p (Function.update x j u) j (x j) :=
          mul_le_mul_of_nonneg_left (move x hx j u hu) (mul_nonneg hy hc)
        _ = _ := mul_right_comm _ _ _
    _ = ∑ z ∈ Z, G z :=
      sum_bij' (fun z _ => flipAt z) (fun z _ => flipAt z) stay stay inv inv (fun _ _ => rfl)
    _ ≤ _ := by
      unfold Z
      rw [sum_product]
      apply sum_le_sum
      intro x hx
      dsimp only [G]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun a _ _ => mul_nonneg (mul_nonneg (positive E small x) (pos x hx j a)) hc)

#print axioms mass_average
end Uniform2754.Menu.Transport.Probe

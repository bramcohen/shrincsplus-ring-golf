import Uniform2752MarkedTail

/-!
# Replace just the third count bound by a joint price

Use the usual unmarked estimate on the part of bad outside every
third-family count event. On the rest, bound each third-family event
jointly with bad before taking the union over boundaries.
-/
set_option autoImplicit false

namespace Uniform2752.Spill
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

theorem marked_spill (w : ι → ℚ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (bad : (Fin q → ι) → Prop) [DecidablePred bad]
    (B₁ B₂ : Fin q → Finset ι) {n₃ n₄ : ℕ} (B₃ : Fin n₃ → Fin q → Finset ι)
    (B₄ : Fin n₄ → Fin q → Finset ι) {m₁ m₂ m₃ m₄ : ℕ} {p₁ p₂ r p₄ : ℚ}
    (h₁ : ∀ l, ∑ i ∈ B₁ l, w i ≤ p₁) (h₂ : ∀ l, ∑ i ∈ B₂ l, w i ≤ p₂)
    (h₃ : ∀ b, ∀ S ∈ powersetCard m₃ (univ : Finset (Fin q)),
      ∑ x : Fin q → ι, piWt w x * ind (bad x) * ind (S ⊆ hits (B₃ b) x) ≤ r)
    (h₄ : ∀ b l, ∑ i ∈ B₄ b l, w i ≤ p₄)
    (cover : ∀ x, bad x → m₁ ≤ (hits B₁ x).card ∨ m₂ ≤ (hits B₂ x).card ∨
      (∃ b, m₃ ≤ (hits (B₃ b) x).card) ∨ ∃ b, m₄ ≤ (hits (B₄ b) x).card) :
    ∑ x : Fin q → ι, piWt w x * ind (bad x) ≤
      (q.choose m₁ : ℚ) * p₁ ^ m₁ + (q.choose m₂ : ℚ) * p₂ ^ m₂ +
        n₃ * ((q.choose m₃ : ℚ) * r) + n₄ * ((q.choose m₄ : ℚ) * p₄ ^ m₄) := by
  classical
  let C (b : Fin n₃) (x : Fin q → ι) := m₃ ≤ (hits (B₃ b) x).card
  let rest (x : Fin q → ι) := bad x ∧ ¬ ∃ b, C b x
  have plain := spill w hw0 hw1 rest B₁ B₂ (fun _ : Fin 0 => B₁) B₄
    (m₁ := m₁) (m₂ := m₂) (m₃ := 0) (m₄ := m₄) (p₃ := 0)
    h₁ h₂ (fun b => Fin.elim0 b) h₄ (by
      intro x hx
      rcases cover x hx.1 with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact (hx.2 h).elim
      · exact .inr (.inr (.inr h)))
  simp only [Nat.cast_zero, zero_mul, add_zero] at plain
  let v (x : Fin q → ι) := piWt w x * ind (bad x)
  have marked : ∑ b, ∑ x : Fin q → ι, v x * ind (C b x) ≤
      n₃ * ((q.choose m₃ : ℚ) * r) := by
    refine le_trans (sum_le_sum fun b _ => marked_tail w hw0 bad (B₃ b) m₃ (h₃ b)) ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [add_right_comm _ (_ * ((q.choose m₃ : ℚ) * r))]
  refine le_trans ?_ (add_le_add plain marked)
  rw [sum_comm (s := univ (α := Fin n₃)), ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have nn : 0 ≤ piWt w x := prod_nonneg fun l _ => hw0 (x l)
  by_cases h : bad x
  · by_cases c : ∃ b, C b x
    · obtain ⟨b, hb⟩ := c
      have nr : ¬ rest x := fun e => e.2 ⟨b, hb⟩
      have one := single_le_sum (f := fun i => v x * ind (C i x)) (s := univ)
        (fun i _ => by unfold v ind; split_ifs <;> simp [nn]) (mem_univ b)
      simpa only [v, ind, if_neg nr, if_pos hb, mul_zero, zero_add, mul_one] using one
    · have hr : rest x := ⟨h,c⟩
      have none (b) : ¬ C b x := fun e => c ⟨b,e⟩
      simp [v, ind, h, hr, none]
  · have nr : ¬ rest x := fun e => h e.1
    simp [v, ind, h, nr]

end Uniform2752.Spill

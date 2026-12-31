import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise

/-!
# The spill union bound of First §8 (Pr[¬A])

`docs/reduction/Uniform2754WorkerThreeEarlyFirst.md` §8 ("Truncation and peaks"), used by
Large §1 for the event `¬A`: with `q` independently drawn labels, if each label lands in its bad
set with probability at most `p`, then at least `m` labels land in their bad sets with
probability at most `C(q,m)·p^m`. The note's spill

    S(u,q) = C(q,34)/u^34 + C(q,19)/(16u)^19 + 10·C(q,13)/B^13 + 11·C(q,15)/1024^15

is this bound applied to its four count limits (33 initial centers, 18 at date four, 12 at each
of ten later boundaries, 14 arrivals in each of eleven blocks), summed by the union bound.

* `ind_le_subsets`: pointwise, `1[m ≤ #{l | x l ∈ B l}] ≤ Σ_{|S| = m} ∏_{l ∈ S} 1[x l ∈ B l]`.
* `subset_mass`: under the product weight `∏ l, w (x l)`, `E ∏_{l∈S} 1[x l ∈ B l] ≤ p^|S|`.
* `tail_choose`: `Σ_x (∏ l, w (x l))·1[m ≤ #{l | x l ∈ B l}] ≤ C(q,m)·p^m`.
* `spill`: four count limits with marginals `p₁ … p₄` give the S(u,q) form, with the block
  limits repeated `n₃`, `n₄` times (10 and 11 in the note).

The weights are a probability law on `ι` (`0 ≤ w`, `Σ w = 1`), and the labels are i.i.d. under
the product law on `Fin q → ι`. The bad sets may depend on the label. Named hypotheses: the
marginal bounds `Σ_{i ∈ B l} w i ≤ p` (in the note 1/u, 1/(16u), 1/B and 4/(2B), from the
interval bounds of §8), and for `spill` that `¬A` lies in the union of the count events. Joint
satisfiability: `p = 1` satisfies every marginal bound, since `w` is a probability law.
-/
set_option autoImplicit false

namespace Uniform2752.Spill
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

/-- The product weight of `q` i.i.d. labels. -/
def piWt (w : ι → ℚ) (x : Fin q → ι) : ℚ := ∏ l, w (x l)

/-- The labels that land in their bad sets. -/
def hits (B : Fin q → Finset ι) (x : Fin q → ι) : Finset (Fin q) := univ.filter (fun l => x l ∈ B l)

def ind (P : Prop) [Decidable P] : ℚ := if P then 1 else 0

omit [Fintype ι] in
theorem prod_ind (B : Fin q → Finset ι) (x : Fin q → ι) (S : Finset (Fin q)) :
    ∏ l ∈ S, ind (x l ∈ B l) = ind (S ⊆ hits B x) := by
  unfold ind
  by_cases h : S ⊆ hits B x
  · rw [if_pos h]
    apply prod_eq_one
    intro l hl
    have := h hl
    simp only [hits, mem_filter, mem_univ, true_and] at this
    rw [if_pos this]
  · rw [if_neg h]
    rw [not_subset] at h
    obtain ⟨l, hl, hn⟩ := h
    apply prod_eq_zero hl
    simp only [hits, mem_filter, mem_univ, true_and] at hn
    rw [if_neg hn]

omit [Fintype ι] in
theorem ind_le_subsets (B : Fin q → Finset ι) (x : Fin q → ι) (m : ℕ) :
    ind (m ≤ (hits B x).card) ≤ ∑ S ∈ powersetCard m univ, ∏ l ∈ S, ind (x l ∈ B l) := by
  simp_rw [prod_ind]
  have nn : ∀ S ∈ powersetCard m (univ : Finset (Fin q)), 0 ≤ ind (S ⊆ hits B x) := by
    intro S _; unfold ind; split <;> norm_num
  unfold ind
  split
  · rename_i h
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq h
    have mem : S ∈ powersetCard m (univ : Finset (Fin q)) :=
      mem_powersetCard.mpr ⟨subset_univ _, hc⟩
    have := single_le_sum nn mem
    unfold ind at this
    rw [if_pos hS] at this
    exact this
  · exact sum_nonneg nn

theorem subset_mass (w : ι → ℚ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (B : Fin q → Finset ι) {p : ℚ} (hp : ∀ l, ∑ i ∈ B l, w i ≤ p) (S : Finset (Fin q)) :
    ∑ x : Fin q → ι, piWt w x * ∏ l ∈ S, ind (x l ∈ B l) ≤ p ^ S.card := by
  have key : ∀ x : Fin q → ι, piWt w x * ∏ l ∈ S, ind (x l ∈ B l) =
      ∏ l, (w (x l) * if l ∈ S then ind (x l ∈ B l) else 1) := by
    intro x
    unfold piWt
    rw [prod_mul_distrib, prod_ite, prod_const_one, mul_one]
    congr 1
    rw [filter_mem_eq_inter, univ_inter]
  simp_rw [key]
  rw [← Fintype.prod_sum (fun l i => w i * if l ∈ S then ind (i ∈ B l) else 1)]
  have mass : ∀ l, ∑ i, w i * ind (i ∈ B l) = ∑ i ∈ B l, w i := by
    intro l
    unfold ind
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  calc ∏ l, ∑ i, w i * (if l ∈ S then ind (i ∈ B l) else 1)
      = ∏ l, (if l ∈ S then ∑ i ∈ B l, w i else 1) := by
        apply prod_congr rfl
        intro l _
        split
        · exact mass l
        · simp only [mul_one]; exact hw1
    _ ≤ ∏ l, (if l ∈ S then p else 1) := by
        apply prod_le_prod
        · intro l _; split
          · exact sum_nonneg (fun i _ => hw0 i)
          · norm_num
        · intro l _; split
          · exact hp l
          · exact le_rfl
    _ = p ^ S.card := by
        rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]

/-- At least `m` of `q` i.i.d. labels in their bad sets: probability `≤ C(q,m)·p^m`. -/
theorem tail_choose (w : ι → ℚ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (B : Fin q → Finset ι) {p : ℚ} (hp : ∀ l, ∑ i ∈ B l, w i ≤ p) (m : ℕ) :
    ∑ x : Fin q → ι, piWt w x * ind (m ≤ (hits B x).card) ≤ (q.choose m : ℚ) * p ^ m := by
  have pw : ∀ x : Fin q → ι, 0 ≤ piWt w x := fun x => prod_nonneg (fun l _ => hw0 (x l))
  calc ∑ x : Fin q → ι, piWt w x * ind (m ≤ (hits B x).card)
      ≤ ∑ x : Fin q → ι, piWt w x *
          ∑ S ∈ powersetCard m univ, ∏ l ∈ S, ind (x l ∈ B l) :=
        sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ind_le_subsets B x m) (pw x))
    _ = ∑ S ∈ powersetCard m (univ : Finset (Fin q)),
          ∑ x : Fin q → ι, piWt w x * ∏ l ∈ S, ind (x l ∈ B l) := by
        simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑ S ∈ powersetCard m (univ : Finset (Fin q)), p ^ m := by
        apply sum_le_sum
        intro S hS
        have := subset_mass w hw0 hw1 B hp S
        rwa [(mem_powersetCard.mp hS).2] at this
    _ = (q.choose m : ℚ) * p ^ m := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The spill: if the bad event lies in the union of `1 + 1 + n₃ + n₄` count events, with limits
`m₁, m₂, m₃, m₄` and marginals `p₁ … p₄`, its probability is at most
`C(q,m₁)p₁^m₁ + C(q,m₂)p₂^m₂ + n₃·C(q,m₃)p₃^m₃ + n₄·C(q,m₄)p₄^m₄`. In the note `m = 34, 19, 13, 15`,
`n₃ = 10`, `n₄ = 11`, and `p = 1/u, 1/(16u), 1/B, 1/1024`. -/
theorem spill (w : ι → ℚ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (bad : (Fin q → ι) → Prop) [DecidablePred bad]
    (B₁ B₂ : Fin q → Finset ι) {n₃ n₄ : ℕ} (B₃ : Fin n₃ → Fin q → Finset ι)
    (B₄ : Fin n₄ → Fin q → Finset ι) {m₁ m₂ m₃ m₄ : ℕ} {p₁ p₂ p₃ p₄ : ℚ}
    (h₁ : ∀ l, ∑ i ∈ B₁ l, w i ≤ p₁) (h₂ : ∀ l, ∑ i ∈ B₂ l, w i ≤ p₂)
    (h₃ : ∀ b l, ∑ i ∈ B₃ b l, w i ≤ p₃) (h₄ : ∀ b l, ∑ i ∈ B₄ b l, w i ≤ p₄)
    (cover : ∀ x, bad x → m₁ ≤ (hits B₁ x).card ∨ m₂ ≤ (hits B₂ x).card ∨
      (∃ b, m₃ ≤ (hits (B₃ b) x).card) ∨ ∃ b, m₄ ≤ (hits (B₄ b) x).card) :
    ∑ x : Fin q → ι, piWt w x * ind (bad x) ≤
      (q.choose m₁ : ℚ) * p₁ ^ m₁ + (q.choose m₂ : ℚ) * p₂ ^ m₂ +
        n₃ * ((q.choose m₃ : ℚ) * p₃ ^ m₃) + n₄ * ((q.choose m₄ : ℚ) * p₄ ^ m₄) := by
  have pw : ∀ x : Fin q → ι, 0 ≤ piWt w x := fun x => prod_nonneg (fun l _ => hw0 (x l))
  have inn : ∀ (P : Prop) [Decidable P], 0 ≤ ind P := by intro P _; unfold ind; split <;> norm_num
  have point : ∀ x : Fin q → ι, ind (bad x) ≤
      ind (m₁ ≤ (hits B₁ x).card) + ind (m₂ ≤ (hits B₂ x).card) +
        ∑ b, ind (m₃ ≤ (hits (B₃ b) x).card) + ∑ b, ind (m₄ ≤ (hits (B₄ b) x).card) := by
    intro x
    have s3 : 0 ≤ ∑ b, ind (m₃ ≤ (hits (B₃ b) x).card) := sum_nonneg (fun b _ => inn _)
    have s4 : 0 ≤ ∑ b, ind (m₄ ≤ (hits (B₄ b) x).card) := sum_nonneg (fun b _ => inn _)
    have a1 := inn (m₁ ≤ (hits B₁ x).card)
    have a2 := inn (m₂ ≤ (hits B₂ x).card)
    by_cases hb : bad x
    · have one : ind (bad x) = 1 := by unfold ind; rw [if_pos hb]
      rw [one]
      rcases cover x hb with c | c | ⟨b, c⟩ | ⟨b, c⟩
      · have : ind (m₁ ≤ (hits B₁ x).card) = 1 := by unfold ind; rw [if_pos c]
        linarith
      · have : ind (m₂ ≤ (hits B₂ x).card) = 1 := by unfold ind; rw [if_pos c]
        linarith
      · have e : ind (m₃ ≤ (hits (B₃ b) x).card) = 1 := by unfold ind; rw [if_pos c]
        have := single_le_sum (f := fun b => ind (m₃ ≤ (hits (B₃ b) x).card))
          (fun b _ => inn _) (mem_univ b)
        linarith
      · have e : ind (m₄ ≤ (hits (B₄ b) x).card) = 1 := by unfold ind; rw [if_pos c]
        have := single_le_sum (f := fun b => ind (m₄ ≤ (hits (B₄ b) x).card))
          (fun b _ => inn _) (mem_univ b)
        linarith
    · have zero : ind (bad x) = 0 := by unfold ind; rw [if_neg hb]
      rw [zero]; linarith
  have t1 := tail_choose w hw0 hw1 B₁ h₁ m₁
  have t2 := tail_choose w hw0 hw1 B₂ h₂ m₂
  have t3 : ∑ b, ∑ x : Fin q → ι, piWt w x * ind (m₃ ≤ (hits (B₃ b) x).card) ≤
      n₃ * ((q.choose m₃ : ℚ) * p₃ ^ m₃) := by
    calc _ ≤ ∑ _b : Fin n₃, (q.choose m₃ : ℚ) * p₃ ^ m₃ :=
          sum_le_sum (fun b _ => tail_choose w hw0 hw1 (B₃ b) (h₃ b) m₃)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have t4 : ∑ b, ∑ x : Fin q → ι, piWt w x * ind (m₄ ≤ (hits (B₄ b) x).card) ≤
      n₄ * ((q.choose m₄ : ℚ) * p₄ ^ m₄) := by
    calc _ ≤ ∑ _b : Fin n₄, (q.choose m₄ : ℚ) * p₄ ^ m₄ :=
          sum_le_sum (fun b _ => tail_choose w hw0 hw1 (B₄ b) (h₄ b) m₄)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have step : ∑ x : Fin q → ι, piWt w x * ind (bad x) ≤
      ∑ x : Fin q → ι, piWt w x * ind (m₁ ≤ (hits B₁ x).card) +
      ∑ x : Fin q → ι, piWt w x * ind (m₂ ≤ (hits B₂ x).card) +
      ∑ b, ∑ x : Fin q → ι, piWt w x * ind (m₃ ≤ (hits (B₃ b) x).card) +
      ∑ b, ∑ x : Fin q → ι, piWt w x * ind (m₄ ≤ (hits (B₄ b) x).card) := by
    rw [sum_comm (f := fun b x => piWt w x * ind (m₃ ≤ (hits (B₃ b) x).card)),
      sum_comm (f := fun b x => piWt w x * ind (m₄ ≤ (hits (B₄ b) x).card)),
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have := mul_le_mul_of_nonneg_left (point x) (pw x)
    simp only [mul_add, mul_sum] at this
    exact this
  linarith

#print axioms ind_le_subsets
#print axioms subset_mass
#print axioms tail_choose
#print axioms spill

end Uniform2752.Spill
-- Paired import measurement W22.I15.

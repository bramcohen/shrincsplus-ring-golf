import Uniform2754BlockCut
namespace Short2755.Primary.RootGame.Alias29.Reentry.BlockCut.Correction
open Contacts Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {α Ω : Type}

private theorem one (n : ℕ) : n.choose 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ n 0,ih,show n.choose 0=1 by cases n <;> rfl]
    omega

/-- Cardinalities suffice for the correction, even without a common label set. -/
theorem counts {a b : ℕ} (h : b ≤ a) :
    (a:ℚ) - b - ((a.choose 2:ℚ) - b.choose 2) ≤
      (if b=0 then (1:ℚ) else 0) - (if a=0 then (1:ℚ) else 0) := by
  induction a, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have step : ((n+1).choose 2:ℚ) = (n:ℚ) + n.choose 2 := by
      rw [Nat.choose_succ_succ n 1,one,Nat.cast_add]
    rw [step,Nat.cast_succ,if_neg (Nat.succ_ne_zero n)]
    by_cases e : n=0
    · rw [if_pos e] at ih
      subst n
      linarith
    rw [if_neg e] at ih
    have hn : (1:ℚ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
    linarith

def clear (A : Finset α) : ℚ := if A=∅ then 1 else 0

def delta (A B : Finset α) : ℚ :=
  ((A.card:ℚ) - B.card) - ((A.card.choose 2:ℚ) - B.card.choose 2)

theorem pointwise {A B : Finset α} (h : B ⊆ A) :
    delta A B ≤ clear B - clear A := by
  simpa only [delta,clear,card_eq_zero] using counts (card_le_card h)

theorem weighted (T : Finset Ω) (w : Ω → ℚ) (A B : Ω → Finset α)
    (nn : ∀ x ∈ T,0 ≤ w x) (sub : ∀ x ∈ T,B x ⊆ A x) :
    (∑ x ∈ T,w x * delta (A x) (B x)) ≤
      (∑ x ∈ T,w x * clear (B x)) - ∑ x ∈ T,w x * clear (A x) := by
  rw [←sum_sub_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (pointwise (sub x hx)) (nn x hx)

theorem moments (T : Finset Ω) (w : Ω → ℚ) (A B : Ω → Finset α)
    (nn : ∀ x ∈ T,0 ≤ w x) (sub : ∀ x ∈ T,B x ⊆ A x) :
    ((∑ x ∈ T,w x * (A x).card) - (∑ x ∈ T,w x * (B x).card)) -
      ((∑ x ∈ T,w x * (A x).card.choose 2) - (∑ x ∈ T,w x * (B x).card.choose 2)) ≤
      (∑ x ∈ T,w x * clear (B x)) - ∑ x ∈ T,w x * clear (A x) := by
  simpa only [delta,mul_sub,sum_sub_distrib] using weighted T w A B nn sub

def misses (X : Finset α) (P : α → Prop) := X.filter fun i => ¬ P i

theorem clear_misses (X : Finset α) (P : α → Prop) :
    clear (misses X P) = if ∀ i ∈ X,P i then 1 else 0 := by
  have e : misses X P = ∅ ↔ ∀ i ∈ X,P i := by
    simp [misses,filter_eq_empty_iff]
  rw [clear,if_congr e rfl rfl]

variable {H : Type} [Fintype H]

theorem cut (r : H → Run) (tag : H → Fin 4 → ℕ) (target : Fin 4 → ℕ)
    (X : Finset (Fin 4)) (F : ℕ → ℚ) (nn : ∀ n,0 ≤ F n) :
    (if ∀ i ∈ X,exactAt r tag target i then F (survivors r) else 0) +
      F (survivors r) * delta (misses X (exactAt r tag target)) (misses X (cutAt r tag target)) ≤
    (if ∀ i ∈ X,cutAt r tag target i then F (survivors r) else 0) := by
  have h : misses X (cutAt r tag target) ⊆ misses X (exactAt r tag target) := by
    intro i hi
    obtain ⟨m,no⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨m,fun p => no (Or.inl p)⟩
  have c := mul_le_mul_of_nonneg_left (pointwise h) (nn (survivors r))
  rw [clear_misses,clear_misses,mul_sub,mul_ite,mul_ite,mul_one,mul_zero] at c
  split_ifs at c ⊢ <;> linarith only [c]

#print axioms pointwise
#print axioms weighted
#print axioms moments
#print axioms cut
end
end Short2755.Primary.RootGame.Alias29.Reentry.BlockCut.Correction

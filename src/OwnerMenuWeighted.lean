import OwnerMenuPrice

/-! Weighted owner price and composition for four simultaneous trees. -/
namespace Uniform2752.TreeCost.Owner
open Finset BigOperators ShrincsGolfCandidate.Match
open ShortCost (rate rate_bounds)
set_option autoImplicit false

variable {X P : Type} [Fintype X] [Fintype P]
variable {n b : ℕ} {o : Draw n}

/-- Increase a demand depending on its own tape to full demand, then
use stability of the prefix on each nonzero fiber. -/
theorem Draw.Upper.weighted (h : o.Upper (fun _ => b))
    (e : X ≃ P × o.Ω) (W : X → ℝ) (nn : ∀ a, 0 ≤ W a)
    (stable : ∀ a, W a ≠ 0 → ∀ c, (e c).1 = (e a).1 → W c = W a)
    (t : X → ℕ) (ht : ∀ a, W a ≠ 0 → t a ≤ n) :
    (𝔼 a, W a * rate ^ o.work (t a) (e a).2) ≤ (𝔼 a, W a) * rate ^ b := by
  rw [← ex_equiv e.symm (fun a => W a * rate ^ o.work (t a) (e a).2),
    ← ex_equiv e.symm W, ex_prod, ex_prod, expect_mul]
  refine ex_le_ex fun p => ?_
  by_cases nz : ∃ a, W (e.symm (p,a)) ≠ 0
  · obtain ⟨a, ha⟩ := nz
    have : Nonempty o.Ω := ⟨a⟩
    have same (c : o.Ω) : W (e.symm (p,c)) = W (e.symm (p,a)) :=
      stable _ ha _ (by simp)
    simp only [Equiv.apply_symm_apply, same, ← mul_expect, Fintype.expect_const]
    exact mul_le_mul_of_nonneg_left
      ((ex_le_ex fun c => pow_le_pow_right₀ rate_bounds.1
        (o.mono c (ht (e.symm (p,c)) (by rw [same]; exact ha)))).trans (h n le_rfl)) (nn _)
  · push Not at nz
    simp [nz]

open Trees

/-- The fourth tree can share its demand with all three lower trees.
A nonzero weight may depend on the prefix but not on the four tapes. -/
theorem weighted_four (price : o.Upper (fun _ => b)) (x : Tape HT1.short) {K L M : ℕ}
    (hK : 2^119 ≤ K) (hL : 2^119 ≤ L) (hM : 2^119 ≤ M)
    (e : X ≃ P × o.Ω × (Regular.ht0Sample K).Ω × (HT1.experiment x L).Ω × (Regular.ht2Sample M).Ω)
    (W : X → ℝ) (nn : ∀ a, 0 ≤ W a)
    (stable : ∀ a, W a ≠ 0 → ∀ c, (e c).1 = (e a).1 → W c = W a)
    (t u v w : X → ℕ)
    (ht : ∀ a, W a ≠ 0 → t a ≤ n ∧ u a ≤ (JoinTails.widths 0).get 0 ∧
      v a ≤ (JoinTails.widths 1).get 0 ∧ w a ≤ (JoinTails.widths 2).get 0) :
    (𝔼 a, W a * rate ^ (o.work (t a) (e a).2.1 +
      (calls ht0 (u a) ((Regular.ht0Sample K).tape (e a).2.2.1) +
       calls ht1 (v a) ((HT1.experiment x L).tape (e a).2.2.2.1) +
       calls ht2 (w a) ((Regular.ht2Sample M).tape (e a).2.2.2.2)))) ≤
    (𝔼 a, W a) * rate ^ (b + 236675) := by
  let _ := (Regular.ht0Sample K).finite
  let _ := (HT1.experiment x L).finite
  let _ := (Regular.ht2Sample M).finite
  let T := (Regular.ht0Sample K).Ω × (HT1.experiment x L).Ω × (Regular.ht2Sample M).Ω
  let rot : X ≃ (P × T) × o.Ω :=
    (e.trans ((Equiv.refl P).prodCongr (Equiv.prodComm o.Ω T))).trans (Equiv.prodAssoc _ _ _).symm
  let f := e.trans (Equiv.prodAssoc P o.Ω T).symm
  let V a := W a * rate ^ o.work n (e a).2.1
  have vp : (𝔼 a, V a) ≤ (𝔼 a, W a) * rate ^ b :=
    price.weighted rot W nn (fun a ha c eq => stable a ha c (Prod.ext_iff.mp eq).1)
      (fun _ => n) (fun _ _ => le_rfl)
  have hr : 0 ≤ rate := zero_le_one.trans rate_bounds.1
  have keep : ∀ a, V a ≠ 0 → ∀ c, (f c).1 = (f a).1 → V c = V a := by
    intro a ha c eq
    have eq' : (e c).2.1 = (e a).2.1 := congrArg Prod.snd eq
    unfold V
    rw [stable _ (mul_ne_zero_iff.mp ha).1 _ (Prod.ext_iff.mp eq).1, eq']
  have bound := weighted_lower x hK hL hM f V
    (fun a => mul_nonneg (nn a) (pow_nonneg hr _)) keep u v w
    (fun a ha => (ht a (mul_ne_zero_iff.mp ha).1).2)
  rw [pow_add, ← mul_assoc]
  refine le_trans ?_ (bound.trans (mul_le_mul_of_nonneg_right vp (pow_nonneg hr _)))
  refine ex_le_ex fun a => ?_
  rw [pow_add, ← mul_assoc]
  by_cases ha : W a = 0
  · simp [V, ha]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rate_bounds.1
      (o.mono _ (ht a ha).1)) (nn a)) (pow_nonneg hr _)

#print axioms Draw.Upper.weighted
#print axioms weighted_four
end Uniform2752.TreeCost.Owner

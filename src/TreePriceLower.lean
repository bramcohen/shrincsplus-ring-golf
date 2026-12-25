import TreePricePrefix
import TreePriceRegular

/-! Prefix prices for one traversal apiece of HT0, HT1 and HT2.
The demand at any root may inspect all three samples. Charge the full
demand to the first two before passing their cost into the prefix.
This keeps each new prefix invariant under replacement of later tapes. -/

namespace Uniform2752.TreeCost
open Trees Finset BigOperators ShrincsGolfCandidate.Match
open ShortCost (rate rate_bounds)
set_option autoImplicit false

variable {X P : Type} [Fintype X] [Fintype P]

namespace Sample.Upper
variable {p q r : Shape} {x : Sample p} {y : Sample q} {z : Sample r} {A B C : ℕ → ℕ}

/-- Move one full traversal into the prefix, leaving a fresh suffix. -/
private theorem carry {S : Type} [Fintype S] (h : x.Upper A) (e : X ≃ P × x.Ω × S)
    (W : X → ℝ) (nn : ∀ a, 0 ≤ W a)
    (stable : ∀ a, W a ≠ 0 → ∀ b, (e b).1 = (e a).1 → W b = W a) :
    let f := e.trans (Equiv.prodAssoc P x.Ω S).symm
    let V a := W a * rate ^ calls p p.out (x.tape (e a).2.1)
    (𝔼 a, V a) ≤ (𝔼 a, W a) * rate ^ A p.out ∧ (∀ a, 0 ≤ V a) ∧
      ∀ a, V a ≠ 0 → ∀ b, (f b).1 = (f a).1 → V b = V a := by
  intro f V
  let rot : X ≃ (P × S) × x.Ω :=
    (e.trans ((Equiv.refl P).prodCongr (Equiv.prodComm x.Ω S))).trans (Equiv.prodAssoc _ _ _).symm
  refine ⟨h.weighted rot W nn (fun a ha b eq => stable a ha b ((Prod.ext_iff.mp eq).1))
    (fun _ => p.out) (fun _ _ => le_rfl), ?_, ?_⟩
  · exact fun a => mul_nonneg (nn a) (pow_nonneg (le_trans zero_le_one rate_bounds.1) _)
  · intro a ha b eq
    have kept : (e b).2.1 = (e a).2.1 := congrArg Prod.snd eq
    have same := stable a (mul_ne_zero_iff.mp ha).1 b ((Prod.ext_iff.mp eq).1)
    unfold V
    rw [same, kept]

/-- All three demands may depend on each other and on the answers.
Only the original weight must be stable with the prefix held fixed. -/
theorem weighted_three (hx : x.Upper A) (hy : y.Upper B) (hz : z.Upper C)
    (e : X ≃ P × x.Ω × y.Ω × z.Ω) (W : X → ℝ) (nn : ∀ a, 0 ≤ W a)
    (stable : ∀ a, W a ≠ 0 → ∀ b, (e b).1 = (e a).1 → W b = W a)
    (u v w : X → ℕ)
    (ht : ∀ a, W a ≠ 0 → u a ≤ p.out ∧ v a ≤ q.out ∧ w a ≤ r.out) :
    (𝔼 a, W a * rate ^ (calls p (u a) (x.tape (e a).2.1) +
      calls q (v a) (y.tape (e a).2.2.1) + calls r (w a) (z.tape (e a).2.2.2))) ≤
    (𝔼 a, W a) * rate ^ (A p.out + B q.out + C r.out) := by
  let _ := x.finite
  let _ := y.finite
  let _ := z.finite
  let f := e.trans (Equiv.prodAssoc P x.Ω (y.Ω × z.Ω)).symm
  let g := f.trans (Equiv.prodAssoc (P × x.Ω) y.Ω z.Ω).symm
  let V a := W a * rate ^ calls p p.out (x.tape (e a).2.1)
  let U a := V a * rate ^ calls q q.out (y.tape (f a).2.1)
  obtain ⟨cx, nx, sx⟩ := hx.carry e W nn stable
  obtain ⟨cy, ny, sy⟩ := hy.carry f V nx sx
  have cz := hz.weighted g U ny sy w fun a ha =>
    (ht a (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2.2
  have hr : 0 ≤ rate := le_trans zero_le_one rate_bounds.1
  refine le_trans (b := 𝔼 a, U a * rate ^ calls r (w a) (z.tape (g a).2)) ?_ ?_
  · refine ex_le_ex fun a => ?_
    change _ ≤ W a * rate ^ calls p p.out (x.tape (e a).2.1) *
      rate ^ calls q q.out (y.tape (e a).2.2.1) * rate ^ calls r (w a) (z.tape (e a).2.2.2)
    by_cases ha : W a = 0
    · simp [ha]
    obtain ⟨hp,hq,_⟩ := ht a ha
    rw [mul_assoc, ← pow_add, mul_assoc, ← pow_add]
    apply mul_le_mul_of_nonneg_left _ (nn a)
    apply pow_le_pow_right₀ rate_bounds.1
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add (calls_mono p _ hp) (calls_mono q _ hq)) _
  · rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact cz.trans (mul_le_mul_of_nonneg_right
      (cy.trans (mul_le_mul_of_nonneg_right cx (pow_nonneg hr _))) (pow_nonneg hr _))

#print axioms weighted_three
end Sample.Upper

/-- With the advertised lists available, this bound holds on every
choice of labels, including exhaustion at any charged join. -/
theorem lower_limit (x : Tape ht0) (y : Tape ht1) (z : Tape ht2) {u v w : ℕ}
    (hu : u ≤ (JoinTails.widths 0).get 0) (hv : v ≤ (JoinTails.widths 1).get 0)
    (hw : w ≤ (JoinTails.widths 2).get 0) :
    calls ht0 u x + calls ht1 v y + calls ht2 w z ≤ 297750 := by
  have a := (calls_le ht0 (t := ht0.out) hu x).trans_eq Regular.limits.1
  have c := (calls_le ht2 (t := ht2.out) hw z).trans_eq Regular.limits.2
  exact Nat.add_le_add (Nat.add_le_add a (HT1.total hv y)) c

/-- One traversal of each of the three lower trees. Each charged join
receives independent raw draws with the indicated range for its tree.
The price is in calls, before charging extra blocks of longer queries. -/
theorem weighted_lower (x : Tape HT1.short) {K L M : ℕ}
    (hK : 2^119 ≤ K) (hL : 2^119 ≤ L) (hM : 2^119 ≤ M)
    (e : X ≃ P × (Regular.ht0Sample K).Ω × (HT1.experiment x L).Ω × (Regular.ht2Sample M).Ω)
    (W : X → ℝ) (nn : ∀ a, 0 ≤ W a)
    (stable : ∀ a, W a ≠ 0 → ∀ b, (e b).1 = (e a).1 → W b = W a)
    (u v w : X → ℕ)
    (ht : ∀ a, W a ≠ 0 → u a ≤ (JoinTails.widths 0).get 0 ∧
      v a ≤ (JoinTails.widths 1).get 0 ∧ w a ≤ (JoinTails.widths 2).get 0) :
    (𝔼 a, W a * rate ^ (calls ht0 (u a) ((Regular.ht0Sample K).tape (e a).2.1) +
      calls ht1 (v a) ((HT1.experiment x L).tape (e a).2.2.1) +
      calls ht2 (w a) ((Regular.ht2Sample M).tape (e a).2.2.2))) ≤
    (𝔼 a, W a) * rate ^ 236675 := by
  have mid : (HT1.experiment x L).Upper (fun _ => 81901) := fun _ h => HT1.tree_moment x hL h
  exact (Regular.ht0_price hK).weighted_three mid (Regular.ht2_price hM) e W nn stable u v w ht

#print axioms lower_limit
#print axioms weighted_lower
end Uniform2752.TreeCost

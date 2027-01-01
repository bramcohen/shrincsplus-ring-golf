import Uniform2752MarkedEarly

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
open _root_.Uniform2752.Spill (hits)

def sweepAllowed {q : ℕ} (c : Tests q) (a : Bucket q) (r : Ticket) : Prop :=
  ¬ (30 ≤ (hits (c.first r) a).card ∨ 16 ≤ (hits (c.second r) a).card ∨
    (∃ b, 13 ≤ (hits (c.center r b) a).card) ∨ ∃ b, 15 ≤ (hits (c.edge r b) a).card)

def sweepCharge (k : Fin 3) (q : ℕ) : ℚ :=
  let u := width k
  (q.choose 30 : ℚ) / u^30 + (q.choose 16 : ℚ) / (16*u)^16 +
    10 * q.choose 13 / (2048 : ℚ)^13 + 11 * q.choose 15 / (1024 : ℚ)^15

theorem sweep_spill {q : ℕ} {k : Fin 3} {c : Tests q} (h : Counts k c)
    (E : Bucket q → Ticket → Prop) :
    prob q (fun a r => ¬ sweepAllowed c a r ∧ E a r) ≤ sweepCharge k q := by
  have cpos : (0:ℚ) < Fintype.card Ticket := by exact_mod_cast Fintype.card_pos
  let w : Ticket → ℚ := fun _ => 1 / (Fintype.card Ticket : ℚ)
  have hw0 : ∀ i, 0 ≤ w i := fun _ => by unfold w; positivity
  have hw1 : ∑ i, w i = 1 := by
    unfold w
    rw [sum_const,card_univ,nsmul_eq_mul]
    field_simp
  have mass (S : Finset Ticket) (p : ℚ) (cap : (S.card : ℚ) ≤ Fintype.card Ticket * p) :
      ∑ i ∈ S, w i ≤ p := by
    unfold w
    rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ cpos]
    exact cap.trans_eq (mul_comm _ _)
  unfold prob
  rw [avg_swap]
  apply avg_le_const
  intro r
  rw [avg_pi]
  let bad := fun a => ¬ sweepAllowed c a r ∧ E a r
  have key := _root_.Uniform2752.Spill.spill w hw0 hw1 bad
    (c.first r) (c.second r) (c.center r) (c.edge r)
    (m₁ := 30) (m₂ := 16) (m₃ := 13) (m₄ := 15)
    (fun l => mass _ _ (h.first r l)) (fun l => mass _ _ (h.second r l))
    (fun b l => mass _ _ (h.center r b l)) (fun b l => mass _ _ (h.edge r b l))
    (fun _ ha => not_not.mp ha.1)
  have eq (a : Bucket q) : Masks.ind (¬ sweepAllowed c a r ∧ E a r) =
      _root_.Uniform2752.Spill.ind (bad a) := by
    unfold Masks.ind _root_.Uniform2752.Spill.ind bad
    split_ifs <;> rfl
  simp_rw [eq]
  refine key.trans (le_of_eq ?_)
  unfold sweepCharge
  push_cast
  simp only [div_pow,one_pow,mul_one,← mul_div_assoc]

theorem sweep_unrestricted (k : Fin 3) (q : ℕ) (E : Bucket q → Ticket → Prop)
    {w t : ℚ} (hw : 0 ≤ w)
    (scheduled : w * (sweepCharge k q +
      prob q (fun a r => E a r ∧ sweepAllowed (physical k q) a r)) ≤ t) :
    w * prob q E ≤ t := by
  let T := sweepAllowed (physical k q)
  have split : prob q E =
      prob q (fun a r => ¬ T a r ∧ E a r) + prob q (fun a r => E a r ∧ T a r) := by
    unfold prob
    rw [← avgPlus]
    refine congrArg avg (funext fun a => ?_)
    rw [← avgPlus]
    refine congrArg avg (funext fun r => ?_)
    by_cases h : T a r <;> simp [Masks.ind,h]
  rw [split]
  exact le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (sweep_spill (physical_counts k q) E) le_rfl) hw) scheduled

#print axioms sweep_unrestricted
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand

import Uniform2752MarkedSpill
import Uniform2752SpillWire

/-!
# Mid-range spill on the true helper-ticket law

For a fixed target and each prescribed set of 13 labels, the third
hypothesis prices the intersection with bad. In LargePhysical2752 §4
take bad to be the union of the middle dates outside the permanent
limits. The proof uses the joint bound once for that whole union.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2752.Spill (hits piWt marked_spill)
open scoped Classical
noncomputable section

private theorem joint_ind (P Q : Prop) [Decidable P] [Decidable Q] :
    _root_.Uniform2752.Spill.ind P * _root_.Uniform2752.Spill.ind Q = Masks.ind (P ∧ Q) := by
  unfold Masks.ind _root_.Uniform2752.Spill.ind
  by_cases h : P <;> by_cases t : Q <;> simp [h,t]

theorem marked_ticket_spill (u : ℚ) (q : ℕ) (bad : Bucket q → Ticket → Prop)
    (B₁ B₂ : Ticket → Fin q → Finset Ticket)
    (B₃ : Ticket → Fin 10 → Fin q → Finset Ticket) (B₄ : Ticket → Fin 11 → Fin q → Finset Ticket)
    (h₁ : ∀ r l, ((B₁ r l).card : ℚ) ≤ Fintype.card Ticket * (1 / u))
    (h₂ : ∀ r l, ((B₂ r l).card : ℚ) ≤ Fintype.card Ticket * (1 / (16 * u)))
    (h₃ : ∀ r b, ∀ S ∈ powersetCard 13 (univ : Finset (Fin q)),
      avg (fun a : Bucket q => Masks.ind (bad a r ∧ S ⊆ hits (B₃ r b) a)) ≤
        (q : ℚ) / 512 / 2048^13)
    (h₄ : ∀ r b l, ((B₄ r b l).card : ℚ) ≤ Fintype.card Ticket * (1 / 1024))
    (cover : ∀ a r, bad a r → 34 ≤ (hits (B₁ r) a).card ∨ 19 ≤ (hits (B₂ r) a).card ∨
      (∃ b, 13 ≤ (hits (B₃ r b) a).card) ∨ ∃ b, 15 ≤ (hits (B₄ r b) a).card) :
    prob q bad ≤
      (q.choose 34 : ℚ) / u^34 + (q.choose 19 : ℚ) / (16*u)^19 +
      (q : ℚ) / 512 * (10 * q.choose 13 / (2048 : ℚ)^13) +
      11 * q.choose 15 / (1024 : ℚ)^15 := by
  have cpos : (0:ℚ) < Fintype.card Ticket := by exact_mod_cast Fintype.card_pos
  set w : Ticket → ℚ := fun _ => 1 / (Fintype.card Ticket : ℚ) with hw
  have hw0 : ∀ i, 0 ≤ w i := fun _ => by positivity
  have hw1 : ∑ i, w i = 1 := by
    rw [hw, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have mass (S : Finset Ticket) (p : ℚ) (h : (S.card : ℚ) ≤ Fintype.card Ticket * p) :
      ∑ i ∈ S, w i ≤ p := by
    rw [hw, sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ cpos]
    exact h.trans_eq (mul_comm _ _)
  unfold prob
  rw [avg_swap]
  apply avg_le_const
  intro r
  rw [avg_pi]
  have joint (b : Fin 10) (S : Finset (Fin q)) (hs : S ∈ powersetCard 13 univ) :
      ∑ a : Bucket q, piWt w a * _root_.Uniform2752.Spill.ind (bad a r) *
        _root_.Uniform2752.Spill.ind (S ⊆ hits (B₃ r b) a) ≤ (q : ℚ) / 512 / 2048^13 := by
    refine le_trans (le_of_eq ?_) (h₃ r b S hs)
    rw [avg_pi]
    refine sum_congr rfl fun a _ => ?_
    rw [hw, mul_assoc, joint_ind]
  have key := marked_spill w hw0 hw1 (fun a => bad a r) (B₁ r) (B₂ r) (B₃ r) (B₄ r)
    (m₁ := 34) (m₂ := 19) (m₃ := 13) (m₄ := 15)
    (fun l => mass _ _ (h₁ r l)) (fun l => mass _ _ (h₂ r l)) joint
    (fun b l => mass _ _ (h₄ r b l)) (fun a => cover a r)
  have e (a : Bucket q) : Masks.ind (bad a r) = _root_.Uniform2752.Spill.ind (bad a r) := by
    unfold Masks.ind _root_.Uniform2752.Spill.ind
    split_ifs <;> rfl
  simp_rw [e]
  refine key.trans (le_of_eq ?_)
  push_cast
  simp only [div_pow,one_pow,mul_one,← mul_div_assoc]
  rw [← mul_assoc (10:ℚ), mul_comm ((q : ℚ) / 512), ← mul_div_assoc]

end
end Short2755.Primary.RootGame.Alias29.Reentry

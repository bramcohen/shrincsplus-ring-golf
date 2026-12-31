import Uniform2752MarkedBand
import Uniform2752MarkedOverlap

/-!
# Single-ticket conditions for the 13-center term

Fix a target and boundary. B tests the prescribed center at this
boundary. D tests a necessary resolution by one helper at a second
date. The two tests are charged jointly for a shared label.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2752.Spill (hits marked_subset)
open scoped Classical
noncomputable section

private theorem center_joint (P Q : Prop) [Decidable P] [Decidable Q] :
    _root_.Uniform2752.Spill.ind P * _root_.Uniform2752.Spill.ind Q = Masks.ind (P ∧ Q) := by
  unfold Masks.ind _root_.Uniform2752.Spill.ind
  by_cases h : P <;> by_cases t : Q <;> simp [h,t]

theorem center_price {q : ℕ} (bad : Bucket q → Prop)
    (B D : Fin q → Finset Ticket)
    (hb : ∀ l, ((B l).card : ℚ) ≤ Fintype.card Ticket * (1 / 2048))
    (hd : ∀ l, ((D l).card : ℚ) ≤ Fintype.card Ticket * (1 / 512))
    (both : ∀ l, ((B l ∩ D l).card : ℚ) ≤ Fintype.card Ticket * (1 / 2048 * (1 / 512)))
    (necessary : ∀ a, bad a → ∃ j, a j ∈ D j)
    (S : Finset (Fin q)) (hs : S ∈ powersetCard 13 univ) :
    avg (fun a : Bucket q => Masks.ind (bad a ∧ S ⊆ hits B a)) ≤
      (q : ℚ) / 512 / 2048^13 := by
  have cpos : (0 : ℚ) < Fintype.card Ticket := by exact_mod_cast Fintype.card_pos
  set w : Ticket → ℚ := fun _ => 1 / (Fintype.card Ticket : ℚ) with hw
  have hw0 : ∀ i, 0 ≤ w i := fun _ => by positivity
  have hw1 : ∑ i, w i = 1 := by
    rw [hw, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have mass (A : Finset Ticket) (p : ℚ) (h : (A.card : ℚ) ≤ Fintype.card Ticket * p) :
      ∑ i ∈ A, w i ≤ p := by
    rw [hw, sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ cpos]
    exact h.trans_eq (mul_comm _ _)
  have key := marked_subset w hw0 hw1 B D S
    (fun l => mass _ _ (hb l)) (fun j => mass _ _ (hd j))
    (fun j _ => mass _ _ (both j)) bad necessary
  rw [(mem_powersetCard.mp hs).2] at key
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · rw [avg_pi]
    refine sum_congr rfl fun a _ => ?_
    rw [hw, mul_assoc, center_joint]
  · ring

end
end Short2755.Primary.RootGame.Alias29.Reentry

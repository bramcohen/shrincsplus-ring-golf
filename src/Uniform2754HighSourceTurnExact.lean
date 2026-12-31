import Uniform2754HighSourceExposure
/-!
`turnExact` (amine-s1).  DRAFT, UNTESTED (not built).  All proofs are explicit.

The fresh-bit EQUALITY the companion row needs: if `Hi` does not look at the direction bit `t` (`Exposed k t Hi`), exactly half of `Hi` has bit `t` equal to `c`.
Proof: overwriting bit `t` by its complement (`Wide.replace` with one bit) is an involution of `Ticket` preserving `Hi` and flipping `Event.turn · t`, so the two halves have equal size.
(`bitAfter` in `Uniform2754HighSourceExposure` only gives `≤ 1/2`.)
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

/-- Overwrite direction bit `t` by its complement. -/
def flipBit (t : ℕ) (y : Ticket) : Ticket :=
  Wide.replace y t (fun _ : Fin 1 => !(Event.turn y t))

theorem turn_replace_self (x : Ticket) (t : ℕ) (b : Bits 1) (h : t < 46) :
    Event.turn (Wide.replace x t b) t = b ⟨0, by omega⟩ := by
  change (Wide.draw (Wide.replace x t b)).2.1 ⟨t, h⟩ = b ⟨0, by omega⟩
  simp only [Wide.replace, Equiv.apply_symm_apply,
    dif_pos (show t ≤ t ∧ t < t + 1 by omega), Nat.sub_self]

theorem turn_flipBit {t : ℕ} (h : t < 46) (y : Ticket) :
    Event.turn (flipBit t y) t = !(Event.turn y t) :=
  turn_replace_self y t _ h

theorem flipBit_flipBit {t : ℕ} (h : t < 46) (y : Ticket) : flipBit t (flipBit t y) = y := by
  have e : Event.turn (flipBit t y) t = !(Event.turn y t) := turn_flipBit h y
  show Wide.replace (flipBit t y) t (fun _ : Fin 1 => !(Event.turn (flipBit t y) t)) = y
  rw [e]
  apply Wide.draw.injective
  simp only [flipBit, Wide.replace, Equiv.apply_symm_apply]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  by_cases hi : t ≤ i.val ∧ i.val < t + 1
  · have hit : i.val = t := by omega
    have hd : (Wide.draw y).2.1 i = Event.turn y t := by
      rw [← hit]; rfl
    simp [hi, hd]
  · have h2 : ¬ (t ≤ i.val ∧ i.val ≤ t) := by omega
    simp [hi, h2]

/-- The tickets of `Hi` whose bit `t` is `c`. -/
def turnSet (t : ℕ) (Hi : Ticket → Prop) (c : Bool) : Finset Ticket :=
  univ.filter (fun y => Hi y ∧ Event.turn y t = c)

theorem prob_eq_card (P : Ticket → Prop) [DecidablePred P] :
    probability P = ((univ.filter P).card : ℚ) / (Fintype.card Ticket : ℚ) := by
  have eg (x : Ticket) : Masks.ind (P x) = if P x then (1:ℚ) else 0 := by
    unfold Masks.ind
    by_cases h : P x <;> simp [h]
  simp only [probability, avg, eg]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

set_option linter.constructorNameAsVariable false in
theorem turnSet_card_eq {k : Fin 3} {t : ℕ} {Hi : Ticket → Prop} (hx : Exposed k t Hi) (v : t < 46) :
    (turnSet t Hi true).card = (turnSet t Hi false).card := by
  have hex : ∀ y, Hi y → Hi (flipBit t y) := fun y hy => hx t le_rfl 1 y _ hy
  refine Finset.card_nbij' (flipBit t) (flipBit t) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [turnSet, Finset.mem_coe, mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨hex y hy.1, by rw [turn_flipBit v, hy.2]; rfl⟩
  · intro y hy
    simp only [turnSet, Finset.mem_coe, mem_filter, mem_univ, true_and] at hy ⊢
    refine ⟨hex y hy.1, ?_⟩
    rw [turn_flipBit v, hy.2]; rfl
  · intro y _; exact flipBit_flipBit v y
  · intro y _; exact flipBit_flipBit v y

set_option linter.constructorNameAsVariable false in
/-- **The fresh-bit equality.**  Under `Exposed k t`, a direction bit `t < 46` is exactly a fair coin. -/
theorem turnExact {k : Fin 3} {t : ℕ} {Hi : Ticket → Prop} (h : Exposed k t Hi) (v : t < 46) (c : Bool) :
    probability (fun y => Hi y ∧ Event.turn y t = c) = probability Hi * (1 / 2) := by
  have heq := turnSet_card_eq h v
  have hs := Finset.card_filter_add_card_filter_not (s := univ.filter Hi)
    (fun y => Event.turn y t = true)
  have e1 : (univ.filter Hi).filter (fun y => Event.turn y t = true) = turnSet t Hi true := by
    ext y; simp [turnSet]
  have e2 : (univ.filter Hi).filter (fun y => ¬ Event.turn y t = true) = turnSet t Hi false := by
    ext y; simp [turnSet]
  rw [e1, e2] at hs
  have hc : 2 * (turnSet t Hi c).card = (univ.filter Hi).card := by
    cases c
    · omega
    · omega
  have hq : (2 : ℚ) * (turnSet t Hi c).card = (univ.filter Hi).card := by exact_mod_cast hc
  have hf : univ.filter (fun y => Hi y ∧ Event.turn y t = c) = turnSet t Hi c :=
    Finset.ext fun y => by simp [turnSet]
  have hP := prob_eq_card (fun y => Hi y ∧ Event.turn y t = c)
  rw [hf] at hP
  rw [hP, prob_eq_card Hi, ← hq]
  generalize ((Fintype.card Ticket : ℕ) : ℚ) = N
  generalize (((turnSet t Hi c).card : ℕ) : ℚ) = a
  ring

#print axioms turnExact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

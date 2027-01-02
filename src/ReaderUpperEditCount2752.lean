import Uniform2754Menu

/-! Independent pair count for ReaderInstalledUpperEdits2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LiveFees
open Finset
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 10000

def WinnerEdits {W A : Type} (offer hit : W → Prop) (accepted : Finset A) : Prop :=
  ∃ (old : W → A) (move : W → A → W) (recover : W → A → W × A),
    ∀ w, offer w → hit w → old w ∈ accepted ∧
      ∀ t, offer (move w t) ∧ recover (move w t) (old w) = (w,t)

theorem winner_bound {W A : Type} [Fintype A] [Nonempty A] (s : Finset W)
    (offer hit : W → Prop) (accepted : Finset A) (price : ℚ)
    (rows : ∀ w, w ∈ s ↔ offer w) (edits : WinnerEdits offer hit accepted)
    (capacity : (accepted.card : ℚ) ≤ Fintype.card A * price) :
    ((s.filter hit).card : ℚ) ≤ s.card * price := by
  obtain ⟨old, move, recover, valid⟩ := edits
  let send : W × A → W × A := fun p => (move p.1 p.2, old p.1)
  have inverse (p : W × A) (hp : p ∈ s.filter hit ×ˢ (univ : Finset A)) :
      recover (send p).1 (send p).2 = p := by
    obtain ⟨hw,hitAt⟩ := mem_filter.mp (mem_product.mp hp).1
    exact ((valid p.1 ((rows _).mp hw) hitAt).2 p.2).2
  have inj : (s.filter hit ×ˢ (univ : Finset A)).card ≤ (s ×ˢ accepted).card := by
    refine card_le_card_of_injOn send ?_ ?_
    · intro p hp
      obtain ⟨hw,hitAt⟩ := mem_filter.mp (mem_product.mp hp).1
      obtain ⟨test,edit⟩ := valid p.1 ((rows _).mp hw) hitAt
      exact mem_product.mpr ⟨(rows _).mpr (edit p.2).1, test⟩
    · intro p hp q hq same
      rw [← inverse p hp, ← inverse q hq, same]
  rw [card_product, card_product, card_univ] at inj
  have bound : (((s.filter hit).card * Fintype.card A : ℕ) : ℚ) ≤
      ((s.card * accepted.card : ℕ) : ℚ) := Nat.cast_le.mpr inj
  rw [Nat.cast_mul, Nat.cast_mul] at bound
  have pos : (0 : ℚ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_right _ pos
  refine bound.trans ((mul_le_mul_of_nonneg_left capacity (Nat.cast_nonneg _)).trans_eq ?_)
  rw [mul_assoc, mul_comm price]

#print axioms winner_bound
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LiveFees

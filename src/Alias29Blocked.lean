import Alias29ReadZero
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable (b s k a c : ℕ) (hs : s ≤ 4)
    (h : s≥2 ∧ a>0 ∨ s=4 ∧ c>0)
include hs h
theorem blockedBill (m : ℕ) (V : Frame.Reward) :
    Frame.activeBill b (profiles s m k a c) V = 0 := by
  unfold Frame.activeBill
  apply sum_eq_zero
  intro x _
  exfalso
  rcases h with h|h
  · let j : Groups k a c := .inr (.inl ⟨0,h.2⟩)
    have e := (x j).1.isLt
    change _ < (cohort s m false).length at e
    have hs' := h.1
    have zero : ∀ i : ℕ, 2 ≤ i → i ≤ 4 → (cohort i m false).length = 0 := by
      intro i hl hu; interval_cases i <;> rfl
    exact Nat.not_lt_zero _ (lt_of_lt_of_eq e (zero s hs' hs))
  · let j : Groups k a c := .inr (.inr ⟨0,h.2⟩)
    have e := (x j).1.isLt
    change _ < (cohort s m true).length at e
    have zero : (cohort s m true).length = 0 := by rw [h.1]; rfl
    exact Nat.not_lt_zero _ (lt_of_lt_of_eq e zero)
theorem blockedFee (q r : ℕ) (z : Count) (tag : ℕ → ℕ → Bool) (F : Next)
    (ht : k+a+c ≤ 28) : blockFee b s q r k a c z tag F = 0 := by
  let e := Equiv.refl (Groups k a c)
  have free := blockedBill b s k a c hs h
  unfold blockFee
  dsimp only
  split
  · rw [← Frame.looseTotal b s k a c e hs ht]
    simp [Frame.combo,e,free]
  · have small : k+a+c ≤ 6 := by omega
    split
    · rw [← Frame.clearedTotal b s k a c e hs small]
      simp [Frame.combo,e,free]
    · unfold mixCost
      dsimp only
      rw [← Frame.mixTotal b s k a c e hs small]
      simp [Frame.combo,e,free]
#print axioms blockedFee
end
end Short2755.Primary.RootGame.Alias29.Reentry

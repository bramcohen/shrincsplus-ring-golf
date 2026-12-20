import Uniform2754HighSourceOrderedEventOrdFrontOrder
import Uniform2754HighSourceOrderedEventOrdIncreasingBlock

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (p : Fin 4) (F : Res → Bool → ℚ)

def forbid (m : Res) (c : Bool) : ℚ := if m p then 0 else F m c

theorem forbid_pay (hn : ∀ m c, 0 ≤ F m c) (hi : Increasing F) :
    FrontPay p (forbid p F) where
  nn m c := by
    unfold forbid
    split
    · exact le_rfl
    exact hn _ _
  mask m n h c := by
    unfold forbid
    by_cases hm : m p = true
    · rw [if_pos hm]
      split
      · exact le_rfl
      exact hn _ _
    have he : n p ≠ true := fun e => hm ((by simpa using h p : n p = true → m p = true) e)
    rw [if_neg hm,if_neg he]
    apply hi.mask
    intro i
    by_cases e : i = p
    · subst i
      exact fun w => (hm w).elim
    simpa [e] using h i
  companion m := by
    unfold forbid
    split
    · exact le_rfl
    exact hi.companion m

theorem joint_front (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (n : ℕ)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    FrontPay p (forbid p (jointPay paid fee tail n)) := by
  apply forbid_pay p _ _ (joint_increasing paid fee tail n hf hn hm)
  intro m c
  apply mul_nonneg _ (hn _ (min_le_left _ _))
  apply prod_nonneg
  intro i _
  split
  · norm_num
  exact (hf i).1

#print axioms joint_front
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound

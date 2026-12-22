import Uniform2754IncompleteD1SplitProduct
import Uniform2754IncompleteD1BatchCharge

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide.Thinning (mass field checkEstimate outputMass batchCharge)
set_option Elab.async false

theorem splitBatch {α : Type} (A : Finset α) (r : Row) (t q : ℕ) (hq : q ≤ 28)
    (s : α → ℕ → State) (x : α → ℕ → ℕ) (pick : α → Marks) (held : ℕ)
    (length : ∀ a ∈ A, (pick a).active.length = held)
    (size : ∀ a ∈ A, ∀ k ≤ q, mass q (x a) k ≠ 0 → k + held ≤ (s a k).center)
    (hi : ∀ a ∈ A, ∀ k ≤ q, mass q (x a) k ≠ 0 → (s a k).center ≤ 28)
    (H : Finset State) (slot : State → ℕ) (n word : ℕ)
    (covered : ∀ a ∈ A, ∀ k ≤ q, mass q (x a) k ≠ 0 → 0 < k →
      ∀ v ∈ strictMoves r t (s a k), target r t (s a k) (heldMarks (s a k) (pick a)) v ∈ H)
    (inside : ∀ y ∈ H, slot y < n)
    (input : ∀ y ∈ H, ∀ k ≤ q, 0 < k →
      ∑ a ∈ A, x a k * splitWeight r t (s a k) (pick a) y ≤ field 704 q word (slot y) k)
    (ok : checkEstimate q n 176 word = true) (f : State → ℚ) (nn : ∀ s, 0 ≤ f s) :
    (∑ a ∈ A, ∑ k ∈ range (q+1), (mass q (x a) k : ℚ) *
      binomial k (afterThin rankPrice r t f (s a k) (pick a))) ≤
      (∑ y ∈ H, ∑ j ∈ range (q+1),
        (outputMass q n 176 word (slot y) j : ℚ) * f (addState (j+held) y)) +
      ∑ a ∈ A, ∑ k ∈ range (q+1),
        (mass q (x a) k : ℚ) * afterThin rankPrice r t f (s a k) (pick a) k := by
  have eq (a) (ha : a ∈ A) := splitChannels H r t q (s a) (mass q (x a)) (pick a)
    (by rw [length a ha]; exact size a ha)
    (fun y k => splitWeight r t (s a k) (pick a) y)
    (fun _ => 1 / 2^176) id (by
      intro k hk nz pos g
      have e := size a ha k hk nz
      exact splitByDestination (pick a) (by omega) (hi a ha k hk nz) H (covered a ha k hk nz pos) g) f
  rw [sum_congr rfl eq,sum_add_distrib,sum_comm]
  refine add_le_add ?_ le_rfl
  apply sum_le_sum
  intro y hy
  refine le_trans (le_of_eq ?_) (batchCharge A x (fun a k => splitWeight r t (s a k) (pick a) y)
    hq le_rfl ok (inside y hy) (input y hy) (fun j => f (addState (j+held) y)) (fun _ => nn _))
  apply sum_congr rfl
  intro a ha
  rw [length a ha]
  rfl

#print axioms splitBatch
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

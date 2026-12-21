import Uniform2754IncompleteD1CloseProduct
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

/-- Combine all strict contributions to each closing destination before
applying the binomial transform and rounding. -/
theorem closeBatch {α : Type} (A : Finset α) {r : Row} {t q : ℕ}
    (close : closing r t = true) (hq : q ≤ 28)
    (s after : α → ℕ → State) (x : α → ℕ → ℕ)
    (reset : ∀ a ∈ A, ∀ k ≤ q, mass q (x a) k ≠ 0 → (s a k).reset r t = after a k)
    (size : ∀ a ∈ A, ∀ k ≤ q, mass q (x a) k ≠ 0 → (after a k).marks.active.length ≤ k)
    (center : ∀ a ∈ A, ∀ k ≤ q, mass q (x a) k ≠ 0 → (after a k).center = k)
    (H : Finset State) (slot : State → ℕ) (n word : ℕ)
    (covered : ∀ a ∈ A, ∀ k ≤ q, mass q (x a) k ≠ 0 → 0 < k →
      ∀ v ∈ strictMoves r t (after a k), target r t (after a k) (after a k).marks v ∈ H)
    (inside : ∀ y ∈ H, slot y < n)
    (input : ∀ y ∈ H, ∀ k ≤ q, 0 < k →
      ∑ a ∈ A, x a k * numeratorAt r t (after a k) y ≤ field 704 q word (slot y) k)
    (ok : checkEstimate q n 128 word = true) (f : State → ℚ) (nn : ∀ s, 0 ≤ f s) :
    (∑ a ∈ A, ∑ k ∈ range (q+1), (mass q (x a) k : ℚ) * step rankPrice r t f (s a k)) ≤
      (∑ y ∈ H, ∑ j ∈ range (q+1),
        (outputMass q n 128 word (slot y) j : ℚ) * f (addState j y)) +
      ∑ a ∈ A, ∑ k ∈ range (q+1),
        (mass q (x a) k : ℚ) * closingValue r t f (after a k) k := by
  have eq (a) (ha : a ∈ A) := closeChannels H close (s a) q (mass q (x a)) (after a)
    (reset a ha) (size a ha) (center a ha) (fun y k => numeratorAt r t (after a k) y)
    (fun _ => 1 / 2^128) id (by
      intro k hk nz pos g
      have e := center a ha k hk nz
      exact closeByDestination close (by omega) (by omega) H (covered a ha k hk nz pos) g) f
  rw [sum_congr rfl eq,sum_add_distrib,sum_comm]
  refine add_le_add ?_ le_rfl
  apply sum_le_sum
  intro y hy
  exact batchCharge A x (fun a k => numeratorAt r t (after a k) y) hq (by decide : 128 ≤ 176)
    ok (inside y hy) (input y hy) (fun j => f (addState j y)) (fun j => nn _)

#print axioms closeBatch
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

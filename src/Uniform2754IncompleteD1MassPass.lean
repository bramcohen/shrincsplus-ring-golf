import Uniform2754IncompleteD1RootBound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

/-- Forward bounds may group contributions before rounding. Only the total
incoming charge needs to dominate the preceding layer. -/
structure MassPass (price : Price) (r : Row) where
  width : 0 < r.width
  eval : ℕ → (State → ℚ) → ℚ
  start : ∀ f, (∀ s, 0 ≤ f s) → value f (initial r) ≤ eval 0 f
  advance : ∀ t ≤ r.last, ∀ f, (∀ s, 0 ≤ f s) →
    eval t (step price r t f) ≤ eval (t+1) f

namespace MassPass
variable {price : Price} {r : Row} (A : MassPass price r)

theorem nn (price : Price) (r : Row) (z : ℕ × ℕ) (u : ℕ) :
    ∀ s, 0 ≤ unrestricted price r z u s := by
  induction u with
  | zero =>
    intro s
    rw [unrestricted,payout]
    split <;> norm_num
  | succ u ih => exact step_nn _ _ _ _ ih

theorem total (z : ℕ × ℕ) (t u : ℕ) (balance : t+u = r.last+1) :
    A.eval t (unrestricted price r z u) ≤ A.eval (r.last+1) (payout z) := by
  induction u generalizing t with
  | zero =>
    rw [Nat.add_zero] at balance
    rw [balance,unrestricted]
  | succ u ih =>
    rw [unrestricted,show r.last-u = t by omega]
    exact (A.advance t (by omega) _ (nn _ _ _ _)).trans (ih (t+1) (by omega))

theorem bound (z : ℕ × ℕ) :
    anchorCost price r z ≤ A.eval (r.last+1) (payout z) / 2^256 := by
  refine (root_bound r A.width _ (nn price r z (r.last+1))).trans ?_
  exact div_le_div_of_nonneg_right ((A.start _ (nn _ _ _ _)).trans
    (A.total z 0 (r.last+1) (by omega))) (by positivity)

#print axioms bound
end MassPass
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

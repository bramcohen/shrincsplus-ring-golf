import Uniform2754IncompleteD1StepFactors
import Uniform2754IncompleteD1ExactLayer

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily
open _root_.Uniform2754.D1.Fresh

variable {r : Row} {t : ℕ}

def familyFold (price : Price) (r : Row) (z : ℕ × ℕ) : ℕ → ℕ → State → ℚ
  | 0, _, s => payout z s
  | u+1, q, s =>
    let t := r.last-u
    if admissible r t s then step price (atLoad r q) t (familyFold price r z u q) s else 0

theorem payoutFactor (r : Row) (z : ℕ × ℕ) :
    represents r z.1 (fun _ => payout z) := by
  intro s
  unfold payout
  by_cases eq : finalClass s = z
  · have count : s.count = z.1 := congrArg Prod.fst eq
    simp only [eq,if_true,count]
    exact Factors.one
  simp only [if_neg eq]
  exact Factors.zero

theorem familyShape (price : Price) (short : r.last ≤ 27) (z : ℕ × ℕ) (u : ℕ) :
    represents r z.1 (familyFold price r z u) := by
  induction u with
  | zero => exact payoutFactor r z
  | succ u ih =>
    intro s
    by_cases h : admissible r (r.last-u) s
    · simp only [familyFold,if_pos h]
      exact stepFactor ih short h price
    simp only [familyFold,if_neg h]
    exact Factors.zero

theorem familyNN (price : Price) (r : Row) (z : ℕ × ℕ) (u q : ℕ) :
    ∀ s, 0 ≤ familyFold price r z u q s := by
  induction u with
  | zero =>
    intro s
    rw [familyFold,payout]
    split <;> norm_num
  | succ u ih =>
    intro s
    rw [familyFold]
    split
    · exact step_nn _ _ _ _ ih _
    exact le_rfl

theorem stepMono (price : Price) (r : Row) (t : ℕ) {f g : State → ℚ}
    (h : ∀ s, f s ≤ g s) (s : State) : step price r t f s ≤ step price r t g s := by
  unfold step
  apply List.sum_le_sum
  intro d _
  exact mul_le_mul_of_nonneg_left (h _) (amount_nn _ _ _ _ _ _)

def unrestricted (price : Price) (r : Row) (z : ℕ × ℕ) : ℕ → State → ℚ
  | 0 => payout z
  | u+1 => step price r (r.last-u) (unrestricted price r z u)

theorem familyLe (price : Price) (r : Row) (z : ℕ × ℕ) (u q : ℕ) :
    ∀ s, familyFold price r z u q s ≤ unrestricted price (atLoad r q) z u s := by
  induction u with
  | zero => intro s; rfl
  | succ u ih =>
    intro s
    rw [familyFold,unrestricted]
    split
    · exact stepMono _ _ _ ih _
    exact (step_nn _ _ _ _ (familyNN price r z u q) s).trans (stepMono _ _ _ ih _)

#print axioms familyLe
#print axioms familyShape
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

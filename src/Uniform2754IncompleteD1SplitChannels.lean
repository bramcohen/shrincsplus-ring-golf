import Uniform2754IncompleteD1SplitShift
import Uniform2754IncompleteD1StrictChannel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide.Thinning
set_option Elab.async false

/-- The anonymous survivors contribute a strict binomial transform. The
selected active lanes shift the resulting center independently. -/
theorem splitChannels {α : Type} (A : Finset α) (r : Row) (t q : ℕ)
    (s : ℕ → State) (m : ℕ → ℕ) (split : Marks)
    (size : ∀ k ≤ q, m k ≠ 0 → k + split.active.length ≤ (s k).center)
    (weight : α → ℕ → ℕ) (rate : α → ℚ) (dest : α → State)
    (localEq : ∀ k ≤ q, m k ≠ 0 → 0 < k → ∀ g : State → ℚ,
      splitBase r t g (s k) split = ∑ a ∈ A, (weight a k : ℚ) * (rate a * g (dest a)))
    (f : State → ℚ) :
    ∑ k ∈ range (q+1), (m k : ℚ) * binomial k (afterThin rankPrice r t f (s k) split) =
      (∑ a ∈ A, ∑ j ∈ range (q+1),
        (strictThin q (fun k => m k * weight a k) j : ℚ) *
          (rate a * f (addState (j + split.active.length) (dest a)))) +
      ∑ k ∈ range (q+1), (m k : ℚ) * afterThin rankPrice r t f (s k) split k := by
  rw [←partialChannel A q m weight
    (fun a j => rate a * f (addState (j + split.active.length) (dest a))),←sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have le := Nat.le_of_lt_succ (mem_range.mp hk)
  by_cases zero : m k = 0
  · simp only [zero,Nat.cast_zero,zero_mul,zero_add]
  have lim := size k le zero
  rw [diagonal,mul_add]
  apply congrArg (· + _)
  apply congrArg ((m k : ℚ) * ·)
  apply partialAt
  intro j hj
  rw [splitShift (by omega : j + split.active.length < (s k).center)]
  exact localEq k le zero (by omega) _

#print axioms splitChannels
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

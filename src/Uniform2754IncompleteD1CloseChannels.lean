import Uniform2754IncompleteD1SurvivorShift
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

theorem closeChannels {α : Type} (A : Finset α)
    {r : Row} {t : ℕ} (close : closing r t = true)
    (s : ℕ → State) (q : ℕ) (m : ℕ → ℕ)
    (after : ℕ → State) (reset : ∀ k ≤ q, m k ≠ 0 → (s k).reset r t = after k)
    (size : ∀ k ≤ q, m k ≠ 0 → (after k).marks.active.length ≤ k)
    (center : ∀ k ≤ q, m k ≠ 0 → (after k).center = k)
    (weight : α → ℕ → ℕ) (rate : α → ℚ) (dest : α → State)
    (localEq : ∀ k ≤ q, m k ≠ 0 → 0 < k → ∀ g : State → ℚ,
      closingValue r t g (after k) 0 = ∑ a ∈ A, (weight a k : ℚ) * (rate a * g (dest a)))
    (f : State → ℚ) :
    ∑ k ∈ range (q+1), (m k : ℚ) * step rankPrice r t f (s k) =
      (∑ a ∈ A, ∑ j ∈ range (q+1),
        (strictThin q (fun k => m k * weight a k) j : ℚ) * (rate a * f (addState j (dest a)))) +
      ∑ k ∈ range (q+1), (m k : ℚ) * closingValue r t f (after k) k := by
  rw [←partialChannel A q m weight (fun a j => rate a * f (addState j (dest a))),
    ←sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have le := Nat.le_of_lt_succ (mem_range.mp hk)
  by_cases zero : m k = 0
  · simp only [zero,Nat.cast_zero,zero_mul,zero_add]
  have eq := center k le zero
  have lim : (after k).marks.active.length ≤ (after k).center := by
    rw [eq]
    exact size k le zero
  rw [closeStep close f _ _ (reset k le zero) lim,eq,diagonal,mul_add]
  apply congrArg (· + _)
  apply congrArg ((m k : ℚ) * ·)
  apply partialAt
  intro j hj
  rw [closingShift (by omega : j < (after k).center)]
  exact localEq k le zero (by omega) _

#print axioms closeChannels
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

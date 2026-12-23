import Uniform2754IncompleteD1SevenKernel
import Uniform2754IncompleteD1YoungScalar

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def YoungValue (r : Row) (z : ℕ × ℕ) (k D : ℕ) (f : State → ℚ) (g : State → ℕ → ℕ) :=
  ∀ s : State, s.flags = 8 → s.group = 7 → s.marks.active.length ≤ s.center →
    s.center ≤ k → f s = classDraw r.lanes s.count z / 2^D * g (youngBase s) (z.1-s.count)

theorem youngReward {r : Row} {z : ℕ × ℕ} {t k D i : ℕ} {f : State → ℚ}
    {g : State → ℕ → ℕ} (hl : r.last = 7) (ht : t = 5 ∨ t = 6)
    (small : k ≤ 30) (ih : YoungValue r z (k+2) D f g)
    (s : State) (flags : s.flags = 8) (group : s.group = 7)
    (m : Marks) (bound : m.active.length ≤ i) (le : i ≤ s.center) (hi : s.center ≤ k)
    (v : Move) (mem : v ∈ youngMoves r t s i) :
    ((r.lanes-s.count).descFactorial v.added : ℚ) * reward rankPrice r t f s m v =
      classDraw r.lanes s.count z / 2^(132+D) *
        youngTerm t g (youngBase s) m (z.1-s.count) v := by
  have early : t ≠ r.last := by omega
  obtain ⟨_,cap,_,_,shift⟩ := youngRangeOf early mem
  have fit := youngFit early mem m bound
  have close : closing r t = false := by rcases ht with rfl|rfl <;> rw [closing,hl] <;> decide
  rw [reward,amount,multiplier,if_neg (by simp [close]),mul_one,
    youngRouteEq hl ht s flags group m v,ih _ rfl rfl
      (by simp only [youngRoute,routeSortedEq]; exact fit)
      (show v.center ≤ k+2 by omega)]
  simp only [youngTerm,←Nat.sub_sub]
  rw [youngScalar _ _ _ _ _ _ _ _ (by omega)]
  by_cases zero : v.weight = 0
  · simp [zero]
  rw [if_neg zero]
  rfl

#print axioms youngReward
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

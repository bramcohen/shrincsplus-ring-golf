import Uniform2754IncompleteD1MiddleCore
import Uniform2754IncompleteD1MiddleScalar
import Uniform2754IncompleteD1MaskClose
import Uniform2754IncompleteD1YoungEnd

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def MiddleValue (r : Row) (b k D : ℕ) (f : State → ℚ) (g : State → ℕ → ℕ) :=
  ∀ s : State, s.marks.active.length ≤ s.center → s.center ≤ k →
    f s = drawFactor r.lanes s.count b / 2^D * g (youngBase s) (b-s.count)

theorem middleRateEq (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move) :
    multiplier rankPrice r t s m v = (middleRate r t s m v : ℚ) / 2^48 := by
  rw [multiplier,middleRate]
  split
  · rw [moveRateEq,unit,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  rw [unit,Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity)]

theorem middleMove {r : Row} {b t k D i : ℕ} {f : State → ℚ}
    {g : State → ℕ → ℕ} (early : t ≠ r.last)
    (small : k ≤ 34) (ih : MiddleValue r b (k+2) D f g)
    (s : State) (m : Marks) (bound : m.active.length ≤ i) (le : i ≤ s.center)
    (hi : s.center ≤ k) (v : Move) (mem : v ∈ youngMoves r t s i) :
    ((r.lanes-s.count).descFactorial v.added : ℚ) * reward rankPrice r t f s m v =
      drawFactor r.lanes s.count b / 2^(180+D) *
        middleTerm r t g (youngBase s) m (b-s.count) v := by
  obtain ⟨_,cap,_,_,shift⟩ := youngRangeOf early mem
  rw [reward,amount,middleRateEq,middleRouteEq,
    ih {middleRoute r t s m v with count := s.count+v.added} (middleFit early mem m bound)
      (show v.center ≤ k+2 by omega)]
  simp only [middleTerm,←Nat.sub_sub]
  rw [middleScalar _ _ _ _ _ _ _ _ _ (by omega)]
  by_cases zero : v.weight = 0
  · simp [zero]
  rw [if_neg zero]
  rfl

#print axioms middleMove
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

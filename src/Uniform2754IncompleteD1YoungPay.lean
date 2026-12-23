import Uniform2754IncompleteD1YoungMode

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def barePay (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (m : Marks) (v : Move) :=
  1 / (2:ℚ)^v.shift * multiplier p r t s m v * f (target r t s m v)

theorem takePay (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (m : Marks) (v : Move) :
    takeFee (barePay p r t f s m) v = reward p r t f s m v := by
  change (v.weight : ℚ) * (1 / (2:ℚ)^v.shift * multiplier p r t s m v *
    f (target r t s m v)) = _
  rw [reward,amount,←mul_assoc,←mul_assoc,mul_one_div]

theorem youngPay {t : ℕ} (ht : t < 8) (p : Price) (r : Row) (f : State → ℚ) (s : State)
    (m : Marks) (i : ℕ) :
    ((uniformMoves r t s i).map (reward p r t f s m)).sum =
      ((youngMoves r t s i).map fun v =>
        ((r.lanes-s.count).descFactorial v.added : ℚ) * reward p r t f s m v).sum := by
  have eq := youngMovesEq ht r s i (barePay p r t f s m)
  have same : takeFee (barePay p r t f s m) = reward p r t f s m := funext (takePay p r t f s m)
  rw [←same,eq,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  exact feeRestore _ _ _

#print axioms youngPay
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

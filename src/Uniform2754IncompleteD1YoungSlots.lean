import Uniform2754IncompleteD1YoungMove

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def restoreSlots (n : ℕ) (v : Move) :=
  {v with weight := n.descFactorial v.added * v.weight}

def takeFee (f : Move → ℚ) (v : Move) :=
  (v.weight : ℚ) * f {v with weight := 0}

theorem youngTotal (r : Row) (t : ℕ) (s : State) (date dist n : ℕ) (early : date < 9) :
    s.total r t true date dist n = n * point r.width date dist true := by
  have same : point r.width date dist (true && decide (t < r.start)) =
      point r.width date dist true := by simp [point,early]
  simp only [State.total,same,Bool.not_true,Bool.false_or,decide_eq_true_eq]
  generalize (if s.group = 7 then r.lanes else 2*s.group) = stale
  split
  · rfl
  next h =>
    rw [←add_mul,Nat.add_sub_of_le (by omega)]

theorem youngOld {t : ℕ} (ht : t < 8) (r : Row) (s : State) (i next w : ℕ) :
    activate r t s i next w false = [] := by
  have age : (if t < r.start then t else t-r.start) < 8 := by split <;> omega
  simp [activate,show ¬(if t < r.start then t else t-r.start) ≥ 9 by omega,
    show ¬(if t < r.start then t else t-r.start) ≥ 8 by omega]

theorem feeRestore (n : ℕ) (f : Move → ℚ) (v : Move) :
    takeFee f (restoreSlots n v) = (n.descFactorial v.added : ℚ) * takeFee f v := by
  simp only [takeFee,restoreSlots,Nat.cast_mul,mul_assoc]

#print axioms youngTotal
#print axioms youngOld
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

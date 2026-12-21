import Uniform2754IncompleteD1ChoiceFees

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j}
variable (e : Frame.Exposure k t u) (z : TurnCase n) (c : Choice n) (F : Fin n → ℕ)

def turnDiscount (_e : Frame.Exposure k t u) := rebate (rowFor k n j) t (u.state.reset (rowFor k n j) t)

def baseFees := waitingFees (clearFees F e.activeSet) e.waiting z (turnDiscount e)

def updatedFees := choiceFees (baseFees e z F)
  (turnDiscount e && !(u.state.reset (rowFor k n j) t).pending) c

theorem baseOff {i : Fin n} (off : i ∉ busySet e) : baseFees e z F i = F i := by
  have inactive : i ∉ e.activeSet := fun h => off (mem_union.mpr (.inl h))
  have free : i ∉ pairSet e.waiting := fun h => off (mem_union.mpr (.inr h))
  rw [baseFees,waitingOff _ _ _ free,clearFees,if_neg inactive]

theorem updatedOff {i : Fin n} (off : i ∉ busySet e ∪ affected c) :
    updatedFees e z c F i = F i := by
  have outside : i ∉ affected c := fun h => off (mem_union.mpr (.inr h))
  rw [updatedFees,choiceOff _ _ outside]
  exact baseOff e z F (fun h => off (mem_union.mpr (.inl h)))

theorem balance (pos : ∀ i, 1 ≤ F i) (ne : ∀ l o, c = .pair l o → l ≠ o)
    (away : ∀ i ∈ affected c, i ∉ busySet e) :
    fees (updatedFees e z c F) * spent F c ≤ fees F * payment e z c := by
  have clear (i) : 1 ≤ clearFees F e.activeSet i := by
    unfold clearFees
    split <;> first | exact le_rfl | exact pos i
  have cap := (waitingCap _ e.waiting z (turnDiscount e) clear
    (fun w hw => (e.pending w hw).1)).trans
    (mul_le_mul_of_nonneg_right (clearCap F e.activeSet pos) (turnFeeNN _ _ _))
  have eq : spent (baseFees e z F) c = spent F c :=
    spentSame fun i hi => baseOff e z F (away i hi)
  rw [←eq,updatedFees,turnDiscount,choiceBalance _ _ _ _ ne,payment,←mul_assoc]
  exact mul_le_mul_of_nonneg_right cap (releasedNN _ _ _ _)

#print axioms balance
#print axioms updatedOff
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

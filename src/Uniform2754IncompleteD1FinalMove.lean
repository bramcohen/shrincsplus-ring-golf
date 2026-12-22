import Uniform2754IncompleteD1CloseStep
import Uniform2754IncompleteD1ThinStrictDot

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem lastDiagonal (r : Row) (f : State → ℚ) (s source : State)
    (eq : source.reset r r.last = s) (size : s.marks.active.length ≤ s.center) :
    step rankPrice r r.last f source = closingValue r r.last f s s.center := by
  have c : closing r r.last = true := by simp [closing]
  rw [closeStep c f s source eq size,diagonal]
  suffices partialBinomial s.center (closingValue r r.last f s) = 0 by rw [this,zero_add]
  apply sum_eq_zero
  intro j hj
  have ne := (mem_range.mp hj).ne
  simp [closingValue,ne]

def finalIdle (s : State) : Move :=
  ⟨s.center,false,0,false,.old,4,s.center+2,false⟩

def finalMasks (r : Row) (s : State) :=
  let x := updated r.last s s.marks (finalIdle s)
  x.active ++ x.retired

def finalTarget (r : Row) (s : State) := target r r.last s s.marks (finalIdle s)

theorem lastIdle (r : Row) (f : State → ℚ) (s : State) (free : s.pending = false) :
    closingValue r r.last f s s.center =
      ((rankPrice r.last true (finalMasks r s) : ℚ) / 2^(s.center+48)) *
        f (finalTarget r s) := by
  have only : moves r r.last s s.center 1 0 = [finalIdle s] := by
    simp [moves,free,finalIdle]
  have h : closingValue r r.last f s s.center = reward rankPrice r r.last f s s.marks (finalIdle s) := by
    simp [closingValue,free,only]
  rw [h,reward]
  apply congrArg (· * f (finalTarget r s))
  have c : closing r r.last = true := by simp [closing]
  simp only [amount,multiplier,c,if_true,beq_self_eq_true,unit,Nat.cast_pow,Nat.cast_ofNat]
  change (↑(4:ℕ) : ℚ) / 2^(s.center+2) * ((rankPrice r.last true (finalMasks r s) : ℚ) / 2^48) = _
  rw [pow_add,pow_add,div_mul_div_comm,div_eq_div_iff (by positivity) (by positivity)]
  norm_num
  ring

#print axioms lastIdle
#print axioms lastDiagonal
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

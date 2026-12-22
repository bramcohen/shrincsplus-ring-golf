import Uniform2754IncompleteD1JumpClose
import Uniform2754IncompleteD1JumpDot
import Uniform2754IncompleteD1JumpFlow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def jumpSteps (r : Row) (f : State → ℚ) : ℕ → State → ℚ
  | 0 => step rankPrice r 3 f
  | d+1 => step rankPrice r (3-(d+1)) (jumpSteps r f d)

theorem jumpValue {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64)
    (last : 4 ≤ r.last) (f : State → ℚ) (c : ℕ) {d k b x n : ℕ} {xs : List ℕ}
    (carry : QuietCarry k b x n xs) (hk : k ≤ 28) (hd : d ≤ 2) :
    jumpSteps r f d (jumpState r c k b xs) =
      jumpDot d k b x n (fun i => f (jumpOut r c i)) := by
  induction d generalizing k b x n xs with
  | zero =>
    rw [jumpSteps,jumpClose lo hi last f c carry]
    split
    · rename_i h
      subst k
      rw [jumpDotZero]
    rename_i h
    exact (jumpDotBase (Nat.pos_of_ne_zero h) hk _ _ _ _).symm
  | succ d ih =>
    have pos : 0 < 3-(d+1) := by omega
    rw [jumpSteps,jumpFlow lo hi last pos (by omega)]
    split
    · rename_i h
      subst k
      rw [jumpDotZero]
    rename_i h
    rw [jumpDotNext (Nat.pos_of_ne_zero h) hk]
    apply congrArg (· / (2:ℚ)^k)
    unfold binomial
    apply sum_congr rfl
    intro i mem
    have le := Nat.le_of_lt_succ (mem_range.mp mem)
    exact congrArg ((k.choose i : ℚ) * ·)
      (ih (carry.next (3-(d+1)) le) (le.trans hk) (by omega))

#print axioms jumpValue
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

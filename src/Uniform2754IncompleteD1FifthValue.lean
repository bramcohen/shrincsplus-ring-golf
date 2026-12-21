import Uniform2754IncompleteD1FifthTerminal
import Uniform2754IncompleteD1FifthScale
import Uniform2754IncompleteD1FamilyFold

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem fifthValue {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64) (hl : r.last = 5)
    (c i : ℕ) (hit : i ≤ 28) (z : ℕ × ℕ) :
    unrestricted rankPrice r z (r.last-3) (jumpOut r c i) =
      (fifthStay i : ℚ) / 2^202 * (if (c,min c 1) = z then 1 else 0) +
      (fifthWait r.width r.lanes c i : ℚ) / 2^202 * (if (c+2,1) = z then 1 else 0) := by
  have a : 4 < r.last := by omega
  have b : r.last < 8 := by omega
  rw [show r.last-3 = 2 by omega,unrestricted,show r.last-1 = 4 by omega,
    unrestricted,Nat.sub_zero,unrestricted,fifthStep lo hi a _ _ _ (fifthReset a b c i) rfl rfl,
    show (jumpOut r c i).center = i from rfl,fifthExtraEq a b,fifthWaitEnd hl c i hit,
    fifthPairScale _ _ _ hit,fifthWait]
  apply congrArg (· + _)
  apply fifthMix i hit
  intro j hj
  rw [fifthIdleEq a b,fifthIdleEnd hl c i j (hj.trans hit)]

#print axioms fifthValue
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

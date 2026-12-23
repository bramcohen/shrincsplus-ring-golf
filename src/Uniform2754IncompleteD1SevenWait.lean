import Uniform2754IncompleteD1SevenRead

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option exponentiation.threshold 512

theorem sevenWaitScale {r : Row} {book : SevenBook} {j b : ℕ}
    (ready : SevenReady r book) (hl : r.last = 7) (hq : r.lanes ≤ 28)
    (hj : j ≤ r.lanes) (hb : b ≤ r.lanes) (w c h : ℕ) :
    seedWaitPay r w c j (sevenTail r (b,h)) =
      ((if min b 1 = h then sevenWait r book w c j b else 0 : ℕ) : ℚ) /
        2^346 / ((r.lanes-b).factorial : ℚ) / 2^124 := by
  rw [seedWaitPay,sevenWait]
  split
  · have item := sevenReadScale hl hb (fifthWaiting c j) rfl rfl (Nat.zero_le _)
      (hj.trans hq) h (digit w (c+2) (seedPair r w j)) (book:=book) (mode:=2) (j:=j)
      (fun _ => ready.wait j hj)
    change _ = ((if min b 1 = h then sevenRead book j 2 (c+2) b
      (digit w (c+2) (seedPair r w j)) else 0 : ℕ) : ℚ) / 2^346 /
        ((r.lanes-b).factorial : ℚ) at item
    rw [←item]
    change _ = _ / ((r.lanes-(c+2)).factorial : ℚ) / 2^124
    ring
  rename_i out
  simp [sevenRead,show ¬(c+2 ≤ b) by omega]

#print axioms sevenWaitScale
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

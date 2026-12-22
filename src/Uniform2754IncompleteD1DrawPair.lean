import Uniform2754IncompleteD1DrawSingle

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (Below digit)
open _root_.Uniform2754.D1.Fresh (drawOut drawNorm slotNorm)
set_option Elab.async false

variable {w n d b x t : ℕ} {r : Row} {s : State}

theorem drawPair (small : r.lanes ≤ 28) (pad : b+10 ≤ w)
    (src : Below w (2^b) x) (hd : d < n) (hc : s.count ≤ r.lanes)
    (flat : uniformAt r t s) (m v : ℕ)
    (entry : m * digit w (d*(r.lanes+1)+s.count) x = slotNorm r.lanes s.count v)
    (a e : Bool) :
    drawPoint r t a (t+1) 1024 * drawPoint r t e (t+1) 1023 *
      (m * drawOut w r.lanes n s.busy (a.toNat+e.toNat) ((!a).toNat+(!e).toNat) x d s.count) =
      slotNorm r.lanes (s.count+(a.toNat+e.toNat))
        (s.total r t a (t+1) 1024 (s.slots r a) *
         s.total r t e (t+1) 1023 (secondSlots r s a e) * v) := by
  have left : s.total r t a (t+1) 1024 (s.slots r a) =
      s.slots r a * drawPoint r t a (t+1) 1024 :=
    totalFlat flat r.lanes _ _ _ a (by rintro rfl; exact Nat.sub_le _ _)
  have right : s.total r t e (t+1) 1023 (secondSlots r s a e) =
      secondSlots r s a e * drawPoint r t e (t+1) 1023 :=
    totalFlat flat r.lanes _ _ _ e
      (by rintro rfl; exact (Nat.sub_le _ _).trans (Nat.sub_le r.lanes _))
  have both : s.slots r a * secondSlots r s a e =
      (s.count-s.busy).descFactorial ((!a).toNat+(!e).toNat) *
      (r.lanes-s.count).descFactorial (a.toNat+e.toNat) := by
    cases a <;> cases e <;>
      simp [State.slots,secondSlots,Nat.descFactorial_succ,mul_comm]
  rw [left,right,drawNorm small pad src hd hc _ _ _ (by cases a <;> cases e <;> decide) m v entry,
    slotNorm,slotNorm,mul_mul_mul_comm (s.slots r a) _ (secondSlots r s a e),both]
  ac_rfl

#print axioms drawPair
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

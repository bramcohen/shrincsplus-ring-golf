import Uniform2754IncompleteD1LaneRates
import Uniform2754IncompleteD1DrawNorm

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

def drawPoint (r : Row) (t : ℕ) (a : Bool) (date dist : ℕ) :=
  point r.width date dist (a && decide (t < r.start))

theorem drawSingle (small : r.lanes ≤ 28) (pad : b+10 ≤ w)
    (src : Below w (2^b) x) (hd : d < n) (hc : s.count ≤ r.lanes)
    (flat : uniformAt r t s) (m v : ℕ)
    (entry : m * digit w (d*(r.lanes+1)+s.count) x = slotNorm r.lanes s.count v)
    (a : Bool) (date dist : ℕ) :
    drawPoint r t a date dist *
      (m * drawOut w r.lanes n s.busy a.toNat (!a).toNat x d s.count) =
      slotNorm r.lanes (s.count+a.toNat)
        (s.total r t a date dist (s.slots r a) * v) := by
  have eq : s.total r t a date dist (s.slots r a) =
      s.slots r a * drawPoint r t a date dist :=
    totalFlat flat r.lanes _ _ _ a (by rintro rfl; exact Nat.sub_le _ _)
  rw [eq,drawNorm small pad src hd hc _ _ _ (by cases a <;> decide) m v entry]
  cases a <;> simp only [slotNorm,State.slots,Bool.toNat_false,Bool.toNat_true,
    Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,
    Nat.descFactorial_zero,Nat.descFactorial_one,one_mul] <;> ac_rfl

#print axioms drawSingle
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

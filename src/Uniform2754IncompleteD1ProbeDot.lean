import Uniform2754IncompleteD1ShiftDot
import Uniform2754IncompleteD1ProbeLimit
import Uniform2754IncompleteD1ProbeLayer
import Uniform2754IncompleteD1DictCap

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (Below digit)
open _root_.Uniform2754.D1.Fresh (shiftDot shiftDotEq)
set_option Elab.async false

def probeDot (r : Row) (t k h a : ℕ) (test : Check) (w cols x i : ℕ) :=
  let ms := maskDict (t%4) a
  shiftDot w cols ms.length x (fun l => routeProbe r t k h test (ms.getD l {}) i)

theorem probeDotEq (r : Row) (t k h a : ℕ) (test : Check)
    {w b cols x : ℕ} (phase : t%4 < 3) (ha : a ≤ activeLimit (t%4))
    (pad : b+63 ≤ w) (src : Below w (2^b) x) (i d : ℕ) (hd : d < cols) :
    let ms := maskDict (t%4) a
    digit w d (probeDot r t k h a test w cols x i) =
      probeMass r t k h test ms.length (fun l => ms.getD l {})
        (fun l => digit w (l*cols+d) x) i := by
  let ms := maskDict (t%4) a
  have hp : t%4 < 4 := by omega
  have size : ms.length ≤ 89 := (dictCap hp ha).2
  have lim (l : ℕ) (hl : l < ms.length) :
      routeProbe r t k h test (ms.getD l {}) i ≤ 2^56 := by
    apply routeLimit
    rw [dictLength hp ha hl]
    unfold activeLimit at ha
    split at ha <;> omega
  have cap : ms.length * (2^56 * 2^b) < 2^w := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) pad)
    rw [←mul_assoc,pow_add,Nat.mul_comm (2^b)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  dsimp only [probeDot,probeMass]
  rw [shiftDotEq _ src cap lim d hd]
  exact sum_congr rfl fun _ _ => mul_comm _ _

#print axioms probeDotEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive

import RetainWarmEarly2752

namespace RetainWarmLink2752
open WarmSource2752 (left owner)
open WarmRep2752 (Inc)
open WarmAnchor2752 (fixed anchor)
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem anchor_eq (q : Nat) (big : Bool) (hq : q ≤ 28) (E : WarmPacked2752.Rows) :
    Inc fixed anchor E = Inc (RetainFrontFields2752.mode q big) RetainFrontFields2752.anchor E := by
  have h : max 1024 ((if big then max 104 (32+6*(q-1)) else 170)*2) = 1024 := by
    split <;> omega
  funext n s i
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Inc, WarmRaw2752.push, fixed, anchor, RetainFrontFields2752.mode,
      RetainFrontFields2752.anchor, Bool.false_eq_true, false_and, if_false, h, Nat.mul_zero]
    rfl

def firstSlot (m : Nat) : Fin 4 :=
  ⟨owner m,by unfold owner; (repeat' split) <;> decide⟩

theorem left_eq (q z m k : Nat) (big : Bool) (hq : q ≤ 28) :
    left (input q z big) m k = RetainFrontFields2752.rows 0 q z (firstSlot m) k m big := by
  unfold left WarmFront2752.rows
  rw [show owner m = (firstSlot m).val by rfl, side_eq, side_eq, WarmAnchor2752.joint,
    anchor_eq q big hq]
  simp only [RetainFrontFields2752.rows, RetainFrontFields2752.strip,
    RetainFrontFields2752.start, Nat.zero_mul, Nat.sub_zero, if_true, Bool.false_eq_true, if_false]
  rfl

end RetainWarmLink2752

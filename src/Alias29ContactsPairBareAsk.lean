import Alias29ContactsPairBareSlots
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 10800
variable (u b k : ℕ) (m : Mask) (v : Bool) (R : ℕ)
def unitAsk (j : Bool) (i : Fin 4) :=
  if j then (if i.val<starts u b then 0 else 128*(16+vacantSize v R i)) else 2

theorem unitAskEq (i : Fin 4) :
    (∑ x, openSeat u b v R m i x) = unitAsk u b v R (masksEquiv m i) i := by
  by_cases h : i∈m
  · have z := seatDigitsEq u b v (unrestricted b) R (highQuad b) m i
    rw [if_pos h] at z
    have t (x : Bool) : seat u b m v (unrestricted b) R i x =
        (radix b)^2*openSeat u b v R m i x := by
      unfold unrestricted
      simp only [seat,openSeat,h,if_true,vacantBooth,
        prod_mul_distrib,prod_const,card_univ,Fintype.card_bool]
    simp only [t,←mul_sum,forceDigit,slotBase] at z
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (limits b).1 2)
    rw [z]
    simp only [unitAsk,masksEquiv,Equiv.coe_fn_mk,decide_eq_true h,if_true]
    split <;> ring
  simp [h,openSeat,masksEquiv,unitAsk]

def askGroup (x : Masks.Mask) :=
  (15+R)^k * (unitAsk u b v R (x 0) 0 * (unitAsk u b v R (x 1) 1 *
    (unitAsk u b v R (x 2) 2*unitAsk u b v R (x 3) 3)))
theorem askGroupEq : openCommon u b k m v R = askGroup u b k v R (masksEquiv m) := by
  simp only [openCommon,centerBase,unitAskEq,askGroup,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  rfl
#print axioms askGroupEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank

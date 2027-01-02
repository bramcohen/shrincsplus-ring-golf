import Uniform2754ChainRadiusProofJointShiftRollValue
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000




def plusK (F G : Kernel) : Kernel := fun i j w => F i j w + G i j w

theorem plusShared (u b q : ℕ) (w : Window) (i j : Bool) (n : Bool → ℕ) (F G : Kernel) :
    sharedAmount u b q w i j n (plusK F G) =
    sharedAmount u b q w i j n F + sharedAmount u b q w i j n G := by
  simp only [sharedAmount,endAmount,portion,plusK]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  split <;> ring

theorem plusAdvance (u b q : ℕ) (w : Window) (i j : Bool) (F G : Kernel) :
    advanceFee u b q w i j (plusK F G) =
    advanceFee u b q w i j F + advanceFee u b q w i j G := by
  simp only [advanceFee,plusShared,mul_add]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  split <;> simp

theorem plusRoll (u q : ℕ) (F G : Kernel) (p : ℕ) :
    rollFee u q (plusK F G) p = plusK (rollFee u q F p) (rollFee u q G p) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    funext i j w
    simp only [rollFee,ih,plusAdvance]
    rfl

def selectPaid (F : Kernel) : Kernel := fun i j y => if j then F i true y else 0

theorem plusEarly (u q b : ℕ) (F G : Kernel) (w : Window) :
    earlyFee u q b (plusK F G) w = earlyFee u q b F w + earlyFee u q b G w := by
  have h (V W : Kernel) : selectPaid (plusK V W) = plusK (selectPaid V) (selectPaid W) := by
    funext i j y
    cases j <;> simp [selectPaid,plusK]
  unfold earlyFee
  rw [plusRoll]
  change advanceFee _ _ _ _ _ _ (selectPaid (plusK _ _)) = _
  rw [h,plusAdvance]
  rfl
#print axioms plusEarly
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric

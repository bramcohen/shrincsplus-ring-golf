import Uniform2754ChainRadiusProofJointShiftCharge
import Uniform2754ChainRadiusProofJointShiftZero
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000



def blank : Window := ⟨0,0,0,0,0,0,0⟩

theorem noCode (u q e l : ℕ) : RefinedGate.integerBlock blank u 0 q e l = 1 := by
  have e0 : erased blank = blank := rfl
  simp only [RefinedGate.integerBlock,e0]
  simp [blank,Reentry.num,blockProduct,palette]

theorem firstCap (u q r : ℕ) :
    _root_.Alias29.Radix.unpack (RefinedGate.capBase blank u 0 q)
      (RefinedGate.capCode blank u 0 q) (r+1) = 0 := by
  simp only [RefinedGate.capCode,RefinedGate.capBase,noCode]
  rw [_root_.Alias29.Radix.unpack]
  exact unpackZero 2 r

theorem emptyAdvance (u q : ℕ) (F : Kernel) :
    advanceFee u 0 q blank false false F = 0 := by
  unfold advanceFee
  apply sum_eq_zero
  intro j _
  cases j with
  | zero =>
    have h (v : Bool) (d : Mask) (i : ℕ) :
        unitCoeff u 0 blank.k (fun _ => 0) (needMask false d) v d i = 0 :=
      emptyTicket _ _ _ _ _
    simp [sharedAmount,endAmount,h,portion]
  | succ j => simp [firstCap]
#print axioms emptyAdvance
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric

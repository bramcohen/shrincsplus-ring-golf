import Uniform2754ChainRadiusProofJointShiftCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000



def rollUnit (u q R : ℕ) : ℕ → ℕ
  | 0 => R
  | t+1 => advanceUnit u (7-(t+1)) q (rollUnit u q R t)

def rollFee (u q : ℕ) (F : Kernel) : ℕ → Kernel
  | 0 => F
  | t+1 => fun i j w => advanceFee u (7-(t+1)) q w i j (rollFee u q F t)

def earlyFee (u q b : ℕ) (F : Kernel) (w : Window) :=
  advanceFee u b q w false false (fun i j y => if j then rollFee u q F (7-(b+1)) i true y else 0)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric

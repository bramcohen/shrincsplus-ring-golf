import Uniform2754RimArithmeticColumn
import Uniform2754RimArithmeticScaleCenter
import Uniform2754RimArithmeticEndCenter
import Uniform2754RimArithmeticEndExact78Share2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 16000000
set_option maxRecDepth 29000

def checkedGuard (c : ℕ) : ℤ := centerValues[c]?.getD 0
def columnEntry (c : ℕ) : ℤ := get (lookup candidate78 c) 0

theorem columnChecked : columnTest centerPacked checkedGuard columnEntry = true := by
  decide +kernel

theorem numerator_center_checked (c : ℕ) (hc : c ≤ 78) :
    numerator c 0 = (get (lookup candidate78 c) 0 : ℤ) :=
  column_sound centerPacked checkedGuard columnEntry centerPacked_eq
    (fun i hi => (centerGuard_eq i hi).symm) columnChecked c hc

theorem transfer_center_le (c : ℕ) (hc : c ≤ 78) :
    transfer c 0 ≤ limit sparseReceipt c 0 := by
  unfold transfer
  rw [numerator_center_checked c hc, Int.cast_natCast]
  exact candidate78_le c 0 hc

#print axioms columnChecked
#print axioms transfer_center_le
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

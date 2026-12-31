import Alias29JoinedPrices
import Uniform2754Margin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
open Contacts Finset Batch Paired Paired.RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536
def scaled (f : RawRates) : RawRates := fun k n => scale * f k n
theorem scaleBill (f : RawRates) :
  largeBill (during (scaled f)) = scale * largeBill (during f) := by
 unfold largeBill
 rw [mul_sum]
 apply sum_congr rfl
 intro k _
 rw [mul_left_comm]
 congr 1
 unfold Load.unscaled
 rw [mul_sum]
 apply sum_congr rfl
 intro i _
 simp only [during,scaled]
 split_ifs <;> ring
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh

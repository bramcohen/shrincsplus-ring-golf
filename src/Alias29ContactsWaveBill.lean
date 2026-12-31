import Alias29ContactsWaveCases
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
theorem largePlus (x y : RawRates) :
  largeBill (fun k i => x k i + y k i) = largeBill x + largeBill y := by
 have h (j : ℕ) (a b : ℚ) :
   (if 28<j then a+b else 0) = (if 28<j then a else 0) + (if 28<j then b else 0) := by
  split <;> simp
 unfold largeBill Load.unscaled
 dsimp only
 simp only [h,mul_add,sum_add_distrib]
def coreHeavy : RawRates := fun k n =>
 if n < edgeCut k then avg (External.regular k n) else 0
end
end Short2755.Primary.RootGame.Alias29.Reentry

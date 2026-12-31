import Uniform2754ChainPhysicalInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open Seam.PhysicalSum.Bands.Cohorts.ChainRim
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
theorem lowBill {X : Quote} (pay : Valid X) {C L R lo : ℚ}
  (budget : (∑ i,cost X i) ≤ C) (late : Edge.late * 10^6 ≤ L)
  (retain : (∑ i : Fin 26, retainedAt i) ≤ R)
  (balance : R + C + L + 9199/1000 ≤ lo) :
  smallBill deepRate ≤ lo / 10^6 := by
 rw [actual_split,retained_exact,le_div_iff₀ (by norm_num : (0:ℚ) < 10^6),
  add_mul, div_mul_cancel₀ _ (by norm_num), outsideSigned]
 linarith only [retain,invoice pay budget late,balance]
structure Prices (X : Quote) where
 three : ℚ
 complete : ℚ
 gap : ℚ
 late : ℚ
 warm : ℚ
 terminal : ℚ
namespace Prices
variable {X : Quote} (p : Prices X)
end Prices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

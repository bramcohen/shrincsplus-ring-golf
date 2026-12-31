import Uniform2752LocalFourM1
import Alias29Balance
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch PhysicalRanks Paths RateAudit
open Seam.PhysicalSum
open scoped Classical
noncomputable section
set_option autoImplicit false
theorem lowCharge_eq (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002) :
  lowCharge S = 10^6 * (5713/4002 : ℚ) * tableCost repairRate := by
 unfold lowCharge Ledger2752.charge
 rw [hS, lowSplit]
 ring
theorem hM1_of_lowCharge (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
  (h : lowCharge S ≤ 10375) :
  10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 := by
 rw [← lowCharge_eq S hS]
 exact h
#print axioms lowCharge_eq
#print axioms hM1_of_lowCharge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

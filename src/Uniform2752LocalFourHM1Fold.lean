import Uniform2752LocalFourHM1Joint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch PhysicalRanks Paths RateAudit
open Seam.PhysicalSum
open scoped Classical
noncomputable section
set_option autoImplicit false
theorem m1_le_10375_balance {F J L : ℚ} (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
  (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
  (joint : totalCost exactRows ≤ J) (late : lateSum ≤ L)
  (balance : F + J + L ≤ 47115/10) :
  lowCharge S ≤ 10375 := by
 have d := deep_le S hS retain (interiorSum_eq ▸ joint) late
  (le_refl (F + 123/1000 + J + L + 9199/1000))
 have p := paired_candidate S hS
 have hlo : F + 123/1000 + J + L + 9199/1000 ≤ 4720822/1000 := by linarith only [balance]
 have m := mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℚ) ≤ 5713/4002)
 unfold lowCharge
 linarith only [d, p, m]
theorem hM1_of_balance {F J L : ℚ} (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
  (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
  (joint : totalCost exactRows ≤ J) (late : lateSum ≤ L)
  (balance : F + J + L ≤ 47115/10) :
  10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 :=
 hM1_of_lowCharge S hS (m1_le_10375_balance S hS retain joint late balance)
theorem hM1_of_fold {F J L : ℚ} (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
  (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
  (joint : totalCost exactRows ≤ J) (late : lateSum ≤ L)
  (hF : F ≤ 1432) (hJ : J ≤ 4271/2) (hL : L ≤ 1144) :
  10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 :=
 hM1_of_balance S hS retain joint late (by linarith only [hF, hJ, hL])
#print axioms m1_le_10375_balance
#print axioms hM1_of_balance
#print axioms hM1_of_fold
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

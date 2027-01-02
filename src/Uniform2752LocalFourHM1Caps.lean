import Uniform2752LocalFourM1
import Alias29Balance
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
noncomputable section
open Finset Contacts Batch PhysicalRanks Paths RateAudit
open Seam.PhysicalSum
open scoped Classical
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

theorem hM1_of_m1 {F I L : ℚ} (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
    (budget : interiorSum ≤ I) (late : lateSum ≤ L)
    (hF : F ≤ 1590) (hI : I ≤ 2034) (hL : L ≤ 1087) :
    10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 :=
  hM1_of_lowCharge S hS (m1_le_10375 S hS retain budget late hF hI hL)
end
noncomputable section
open Finset Contacts Batch PhysicalRanks Paths RateAudit
open Seam.PhysicalSum
open scoped Classical
set_option autoImplicit false

/-- The low charge at the re-cap `F ≤ 1533.5`, `I ≤ 2034`, `L ≤ 1144`. -/
theorem m1_le_10375_caps {F I L : ℚ} (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
    (budget : interiorSum ≤ I) (late : lateSum ≤ L)
    (hF : F ≤ 15335/10) (hI : I ≤ 2034) (hL : L ≤ 1144) :
    lowCharge S ≤ 10375 := by
  have d := deep_le S hS retain budget late (le_refl (F + 123/1000 + I + L + 9199/1000))
  have p := paired_candidate S hS
  have hlo : F + 123/1000 + I + L + 9199/1000 ≤ 4720822/1000 := by linarith only [hF, hI, hL]
  have m := mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℚ) ≤ 5713/4002)
  unfold lowCharge
  linarith only [d, p, m]

/-- `hM1` of `security_images2752` at the re-cap. -/
theorem hM1_of_caps {F I L : ℚ} (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
    (budget : interiorSum ≤ I) (late : lateSum ≤ L)
    (hF : F ≤ 15335/10) (hI : I ≤ 2034) (hL : L ≤ 1144) :
    10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 :=
  hM1_of_lowCharge S hS (m1_le_10375_caps S hS retain budget late hF hI hL)

/-- The batched late target is within the late cap. -/
theorem batched_late_le_cap : (1199570944 : ℚ) / 2^20 ≤ 1144 := by norm_num
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

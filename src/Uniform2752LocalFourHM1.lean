import Uniform2752LocalFourM1Core
import Alias29Balance

/-! Statement and proofs; built by the lead before landing.

LocalFour, the form of `hM1` in `security_images2752`. `Ledger2752.charge S x = S.scale * (x * 10^6)`
and `lowSplit : tableCost repairRate = smallBill pairedRate + smallBill deepRate`, so at the scale
`5713/4002` the low charge `lowCharge S` is exactly `10^6 * (5713/4002) * tableCost repairRate`
(`lowCharge_eq`). `hM1_of_lowCharge` and `hM1_of_m1` give
`10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375`, the hypothesis `hM1` of the security theorem,
from `lowCharge S ≤ 10375` and from the four named hypotheses of `m1_le_10375`. -/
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

theorem hM1_of_m1 {F I L : ℚ} (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
    (budget : interiorSum ≤ I) (late : lateSum ≤ L)
    (hF : F ≤ 1590) (hI : I ≤ 2034) (hL : L ≤ 1087) :
    10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 :=
  hM1_of_lowCharge S hS (m1_le_10375 S hS retain budget late hF hI hL)

#print axioms lowCharge_eq
#print axioms hM1_of_lowCharge
#print axioms hM1_of_m1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

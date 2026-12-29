import Uniform2752LocalFourHM1Fold

/-! LowBalance2752.md, using the tick conclusion of Bands.joint_of_kernel. -/
namespace Alias29.U2752
open _root_.Short2755.Primary.RootGame.Alias29.Reentry
open Ordinary2754.Triple.Repair.Lag.Physical
set_option autoImplicit false

/-- At F = 1136 the original per-case Bands total fits the low bill. -/
theorem images2752_low_bill_of_bands
    (retain : (∑ i : Fin 26, Ordinary2754.retainedAt i) ≤ 1136 + 123/1000)
    (joint : 2^20 * totalCost exactRows ≤ 2530580843) (late : lateSum ≤ 1144) :
    10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 := by
  have hj : totalCost exactRows ≤ 2530580843 / 2^20 :=
    (le_div_iff₀ (by decide +kernel : (0 : ℚ) < 2^20)).mpr
      (by rw [mul_comm]; exact joint)
  exact hM1_of_balance (F := 1136)
    ({ scale := 5713/4002, pad := 0, budget := 0, linCap := 0, heavyCap := 0 } : Ledger2752.Sheet)
    rfl retain hj late (by decide +kernel)

#print axioms images2752_low_bill_of_bands
end Alias29.U2752

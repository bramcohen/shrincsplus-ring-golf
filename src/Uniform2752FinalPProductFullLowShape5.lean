import Uniform2752FinalPProductFullLowFast
import Uniform2752FinalPProductFullLowShape5Part0
import Uniform2752FinalPProductFullLowShape5Part1
import Uniform2752FinalPProductFullLowShape5Part2

/-!
Base-`2 ^ 768` kernel certificate `collapsedRows768_5` and exact template
identity `fullLow_template_eq_5` for shape `5` across all `k + m ≤ 28` and `i ≤ k + m`,
verified against `Reentry.ChainBins.Spill.plane5`.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Uniform2754.ChainDetailed.Product

open Short2755.Primary.RootGame.Alias29

theorem valid5_0_29 : RowsValid 11 kt5 col5.2 fullLow 5 0 29 :=
  RowsValid.next (RowsValid.next valid5_0_7 valid5_7_16) valid5_16_29

theorem row5_all (k : ℕ) (hk : k < 29) :
    checkCenterRow768 11 kt5 col5.2 fullLow 5 k = true :=
  valid5_0_29 k (Nat.zero_le k) hk

theorem row5_0 : checkCenterRow768 11 kt5 col5.2 fullLow 5 0 = true := row5_all 0 (by decide)
theorem row5_1 : checkCenterRow768 11 kt5 col5.2 fullLow 5 1 = true := row5_all 1 (by decide)
theorem row5_2 : checkCenterRow768 11 kt5 col5.2 fullLow 5 2 = true := row5_all 2 (by decide)
theorem row5_3 : checkCenterRow768 11 kt5 col5.2 fullLow 5 3 = true := row5_all 3 (by decide)
theorem row5_4 : checkCenterRow768 11 kt5 col5.2 fullLow 5 4 = true := row5_all 4 (by decide)
theorem row5_5 : checkCenterRow768 11 kt5 col5.2 fullLow 5 5 = true := row5_all 5 (by decide)
theorem row5_6 : checkCenterRow768 11 kt5 col5.2 fullLow 5 6 = true := row5_all 6 (by decide)
theorem row5_7 : checkCenterRow768 11 kt5 col5.2 fullLow 5 7 = true := row5_all 7 (by decide)
theorem row5_8 : checkCenterRow768 11 kt5 col5.2 fullLow 5 8 = true := row5_all 8 (by decide)
theorem row5_9 : checkCenterRow768 11 kt5 col5.2 fullLow 5 9 = true := row5_all 9 (by decide)
theorem row5_10 : checkCenterRow768 11 kt5 col5.2 fullLow 5 10 = true := row5_all 10 (by decide)
theorem row5_11 : checkCenterRow768 11 kt5 col5.2 fullLow 5 11 = true := row5_all 11 (by decide)
theorem row5_12 : checkCenterRow768 11 kt5 col5.2 fullLow 5 12 = true := row5_all 12 (by decide)
theorem row5_13 : checkCenterRow768 11 kt5 col5.2 fullLow 5 13 = true := row5_all 13 (by decide)
theorem row5_14 : checkCenterRow768 11 kt5 col5.2 fullLow 5 14 = true := row5_all 14 (by decide)
theorem row5_15 : checkCenterRow768 11 kt5 col5.2 fullLow 5 15 = true := row5_all 15 (by decide)
theorem row5_16 : checkCenterRow768 11 kt5 col5.2 fullLow 5 16 = true := row5_all 16 (by decide)
theorem row5_17 : checkCenterRow768 11 kt5 col5.2 fullLow 5 17 = true := row5_all 17 (by decide)
theorem row5_18 : checkCenterRow768 11 kt5 col5.2 fullLow 5 18 = true := row5_all 18 (by decide)
theorem row5_19 : checkCenterRow768 11 kt5 col5.2 fullLow 5 19 = true := row5_all 19 (by decide)
theorem row5_20 : checkCenterRow768 11 kt5 col5.2 fullLow 5 20 = true := row5_all 20 (by decide)
theorem row5_21 : checkCenterRow768 11 kt5 col5.2 fullLow 5 21 = true := row5_all 21 (by decide)
theorem row5_22 : checkCenterRow768 11 kt5 col5.2 fullLow 5 22 = true := row5_all 22 (by decide)
theorem row5_23 : checkCenterRow768 11 kt5 col5.2 fullLow 5 23 = true := row5_all 23 (by decide)
theorem row5_24 : checkCenterRow768 11 kt5 col5.2 fullLow 5 24 = true := row5_all 24 (by decide)
theorem row5_25 : checkCenterRow768 11 kt5 col5.2 fullLow 5 25 = true := row5_all 25 (by decide)
theorem row5_26 : checkCenterRow768 11 kt5 col5.2 fullLow 5 26 = true := row5_all 26 (by decide)
theorem row5_27 : checkCenterRow768 11 kt5 col5.2 fullLow 5 27 = true := row5_all 27 (by decide)
theorem row5_28 : checkCenterRow768 11 kt5 col5.2 fullLow 5 28 = true := row5_all 28 (by decide)

/-- Full base-`2 ^ 768` survivor certificate for shape `5`. -/
theorem collapsedRows768_5 :
    checkCollapsedRows768 11 kt5
      (collapsePlane 11 kt5 (planeSide 5) Uniform2754.Small.Packed.Dense.S5.data)
      fullLow 5 = true :=
  collapsedRows768_of_parts wf5_ok col5_ok row5_all

noncomputable section

/-- Exact template equality `Spill.template 5 k m i = fullLow 5 k m i` for all `k + m ≤ 28`, `i ≤ k + m`. -/
theorem fullLow_template_eq_5 {k m : ℕ} (hk : k + m ≤ 28) {i : ℕ} (hi : i ≤ k + m) :
    Reentry.ChainBins.Spill.template 5 k m i = fullLow 5 k m i :=
  template_eq_of_collapsedRows768 (by norm_num : 5 < 6)
    Reentry.ChainBins.Spill.plane5 collapsedRows768_5 hk hi

#print axioms collapsedRows768_5
#print axioms fullLow_template_eq_5
end
end Uniform2754.ChainDetailed.Product

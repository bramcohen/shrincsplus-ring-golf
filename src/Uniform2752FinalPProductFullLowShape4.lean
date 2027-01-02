import Uniform2752FinalPProductFullLowFast
import Uniform2752FinalPProductFullLowShape4Part0
import Uniform2752FinalPProductFullLowShape4Part1
import Uniform2752FinalPProductFullLowShape4Part2

/-!
Base-`2 ^ 768` kernel certificate `collapsedRows768_4` and exact template
identity `fullLow_template_eq_4` for shape `4` across all `k + m ≤ 28` and `i ≤ k + m`,
verified against `Reentry.ChainBins.Spill.plane4`.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Uniform2754.ChainDetailed.Product

open Short2755.Primary.RootGame.Alias29

theorem valid4_0_29 : RowsValid 12 kt4 col4.2 fullLow 4 0 29 :=
  RowsValid.next (RowsValid.next valid4_0_7 valid4_7_16) valid4_16_29

theorem row4_all (k : ℕ) (hk : k < 29) :
    checkCenterRow768 12 kt4 col4.2 fullLow 4 k = true :=
  valid4_0_29 k (Nat.zero_le k) hk

theorem row4_0 : checkCenterRow768 12 kt4 col4.2 fullLow 4 0 = true := row4_all 0 (by decide)
theorem row4_1 : checkCenterRow768 12 kt4 col4.2 fullLow 4 1 = true := row4_all 1 (by decide)
theorem row4_2 : checkCenterRow768 12 kt4 col4.2 fullLow 4 2 = true := row4_all 2 (by decide)
theorem row4_3 : checkCenterRow768 12 kt4 col4.2 fullLow 4 3 = true := row4_all 3 (by decide)
theorem row4_4 : checkCenterRow768 12 kt4 col4.2 fullLow 4 4 = true := row4_all 4 (by decide)
theorem row4_5 : checkCenterRow768 12 kt4 col4.2 fullLow 4 5 = true := row4_all 5 (by decide)
theorem row4_6 : checkCenterRow768 12 kt4 col4.2 fullLow 4 6 = true := row4_all 6 (by decide)
theorem row4_7 : checkCenterRow768 12 kt4 col4.2 fullLow 4 7 = true := row4_all 7 (by decide)
theorem row4_8 : checkCenterRow768 12 kt4 col4.2 fullLow 4 8 = true := row4_all 8 (by decide)
theorem row4_9 : checkCenterRow768 12 kt4 col4.2 fullLow 4 9 = true := row4_all 9 (by decide)
theorem row4_10 : checkCenterRow768 12 kt4 col4.2 fullLow 4 10 = true := row4_all 10 (by decide)
theorem row4_11 : checkCenterRow768 12 kt4 col4.2 fullLow 4 11 = true := row4_all 11 (by decide)
theorem row4_12 : checkCenterRow768 12 kt4 col4.2 fullLow 4 12 = true := row4_all 12 (by decide)
theorem row4_13 : checkCenterRow768 12 kt4 col4.2 fullLow 4 13 = true := row4_all 13 (by decide)
theorem row4_14 : checkCenterRow768 12 kt4 col4.2 fullLow 4 14 = true := row4_all 14 (by decide)
theorem row4_15 : checkCenterRow768 12 kt4 col4.2 fullLow 4 15 = true := row4_all 15 (by decide)
theorem row4_16 : checkCenterRow768 12 kt4 col4.2 fullLow 4 16 = true := row4_all 16 (by decide)
theorem row4_17 : checkCenterRow768 12 kt4 col4.2 fullLow 4 17 = true := row4_all 17 (by decide)
theorem row4_18 : checkCenterRow768 12 kt4 col4.2 fullLow 4 18 = true := row4_all 18 (by decide)
theorem row4_19 : checkCenterRow768 12 kt4 col4.2 fullLow 4 19 = true := row4_all 19 (by decide)
theorem row4_20 : checkCenterRow768 12 kt4 col4.2 fullLow 4 20 = true := row4_all 20 (by decide)
theorem row4_21 : checkCenterRow768 12 kt4 col4.2 fullLow 4 21 = true := row4_all 21 (by decide)
theorem row4_22 : checkCenterRow768 12 kt4 col4.2 fullLow 4 22 = true := row4_all 22 (by decide)
theorem row4_23 : checkCenterRow768 12 kt4 col4.2 fullLow 4 23 = true := row4_all 23 (by decide)
theorem row4_24 : checkCenterRow768 12 kt4 col4.2 fullLow 4 24 = true := row4_all 24 (by decide)
theorem row4_25 : checkCenterRow768 12 kt4 col4.2 fullLow 4 25 = true := row4_all 25 (by decide)
theorem row4_26 : checkCenterRow768 12 kt4 col4.2 fullLow 4 26 = true := row4_all 26 (by decide)
theorem row4_27 : checkCenterRow768 12 kt4 col4.2 fullLow 4 27 = true := row4_all 27 (by decide)
theorem row4_28 : checkCenterRow768 12 kt4 col4.2 fullLow 4 28 = true := row4_all 28 (by decide)

/-- Full base-`2 ^ 768` survivor certificate for shape `4`. -/
theorem collapsedRows768_4 :
    checkCollapsedRows768 12 kt4
      (collapsePlane 12 kt4 (planeSide 4) Uniform2754.Small.Packed.Dense.S4.data)
      fullLow 4 = true :=
  collapsedRows768_of_parts wf4_ok col4_ok row4_all

noncomputable section

/-- Exact template equality `Spill.template 4 k m i = fullLow 4 k m i` for all `k + m ≤ 28`, `i ≤ k + m`. -/
theorem fullLow_template_eq_4 {k m : ℕ} (hk : k + m ≤ 28) {i : ℕ} (hi : i ≤ k + m) :
    Reentry.ChainBins.Spill.template 4 k m i = fullLow 4 k m i :=
  template_eq_of_collapsedRows768 (by norm_num : 4 < 6)
    Reentry.ChainBins.Spill.plane4 collapsedRows768_4 hk hi

#print axioms collapsedRows768_4
#print axioms fullLow_template_eq_4
end
end Uniform2754.ChainDetailed.Product

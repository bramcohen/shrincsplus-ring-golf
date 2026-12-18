import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic

/- Exact arithmetic of the five high deep passes, in micro-G.
   Each subtotal is the unrounded price after that pass. The transfer
   arguments are not assumed here; this fixes the numbers they must reach. -/
namespace Uniform2754.HighDeep

def unit : ℚ := 4294967296000000
def tick : ℚ := 1 / 2^20
def scale : ℚ := 4379 / 4002

def first : ℚ := 5916866354879448827 / unit
def second : ℚ := 4790742453951448827 / unit
def third : ℚ := 4592388882111448827 / unit
def fourth : ℚ := 4466260209343448827 / unit
def fifth : ℚ := 4453959876287448827 / unit

/-- Each pass deducts a whole number of ticks from the previous subtotal. -/
theorem steps :
    second = first - 274932593 * tick ∧ third = second - 48426165 * tick ∧
    fourth = third - 30793133 * tick ∧ fifth = fourth - 3003011 * tick := by
  unfold first second third fourth fifth unit tick
  norm_num

/-- The rounded ceilings 1378, 1116, 1070, 1040 and 1038 are each tight. -/
theorem ceilings :
    1377 < first ∧ first ≤ 1378 ∧ 1115 < second ∧ second ≤ 1116 ∧
    1069 < third ∧ third ≤ 1070 ∧ 1039 < fourth ∧ fourth ≤ 1040 ∧
    1037 < fifth ∧ fifth ≤ 1038 := by
  unfold first second third fourth fifth unit
  norm_num

/-- Scaled ceilings after each pass, against the target 1136. -/
theorem scaled :
    1507 < scale*1378 ∧ scale*1378 ≤ 1508 ∧ 1221 < scale*1116 ∧ scale*1116 ≤ 1222 ∧
    1170 < scale*1070 ∧ scale*1070 ≤ 1171 ∧ 1137 < scale*1040 ∧ scale*1040 ≤ 1138 ∧
    1135 < scale*1038 ∧ scale*1038 ≤ 1136 := by
  unfold scale
  norm_num

/-- The form taken by the rest hypothesis of residualLedger at d = 1038. -/
theorem rest_of_fifth {x : ℚ} (h : x ≤ fifth / 10^6) : x ≤ 1038 / 10^6 :=
  h.trans (div_le_div_of_nonneg_right ceilings.2.2.2.2.2.2.2.2.2 (by norm_num))

end Uniform2754.HighDeep

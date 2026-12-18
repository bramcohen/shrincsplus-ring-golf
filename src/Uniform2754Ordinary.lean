import Uniform2754OrdinarySplit
import Uniform2754OrdinaryPrices
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

/-- Use only positive overruns, before weighting. No shortfall in another
    family is needed to pay for a row's error. -/
def excessAt (actual : RawRates) (num : ℕ → ℕ → ℕ) (k : Fin 3) (i : Fin 28) :=
  max 0 (actual k (i.val+1) - quote num k i)

def error : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else
    excessAt (inner short) shortNum k i +
      (if i.val+1 < 10 then 0 else excessAt (inner long) longNum k i) +
      excessAt (inner gapAt) gapNum k i + excessAt outer edgeNum k i

theorem quoteNN (num : ℕ → ℕ → ℕ) (k : Fin 3) (i : Fin 28) :
    0 ≤ quote num k i :=
  mul_nonneg (Load.capPos k) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem row (k : Fin 3) (i : Fin 28) :
    deepRate k (i.val+1) ≤ quoted k i + error k i := by
  unfold error quoted
  split
  · rename_i h
    rw [tiny k _ h,add_zero]
    exact add_nonneg (add_nonneg (add_nonneg (quoteNN ..) (quoteNN ..)) (quoteNN ..)) (quoteNN ..)
  have pay (a : RawRates) (x : ℕ → ℕ → ℕ) :
      a k (i.val+1) ≤ quote x k i + excessAt a x k i := by
    rw [add_comm (quote x k i)]
    exact sub_le_iff_le_add.mp (le_max_right ..)
  have large : inner long k (i.val+1) ≤ quote longNum k i +
      (if i.val+1 < 10 then 0 else excessAt (inner long) longNum k i) := by
    split
    · rename_i h
      rw [noLong k _ h,add_zero]
      exact quoteNN ..
    exact pay ..
  rw [Ordinary2754.split]
  refine (add_le_add (add_le_add (add_le_add (pay (inner short) shortNum) large)
    (pay (inner gapAt) gapNum)) (pay outer edgeNum)).trans_eq ?_
  ring

theorem measured : smallBill deepRate ≤ 261270/10^8 + tableCost error := by
  refine (tableMono row).trans ?_
  rw [tablePlus]
  exact add_le_add total le_rfl

theorem scaledMeasured : (151/138:ℚ) * smallBill deepRate ≤
    (151/138) * (261270/10^8 + tableCost error) :=
  mul_le_mul_of_nonneg_left measured (by norm_num)

theorem scaled (h : tableCost error ≤ 2103596/10^10) :
    (151/138:ℚ) * smallBill deepRate ≤ 3089/10^6 := by
  refine scaledMeasured.trans ?_
  linarith only [h]

theorem reserve (h : tableCost error ≤ 20998819/10^11) :
    smallBill deepRate ≤ 2823/10^6 := by
  linarith only [h,measured]

#print axioms measured
#print axioms scaled
#print axioms reserve
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754

import Fractional
import Menu
namespace Short2755.Primary.Grid.Join.CoverageSplit.Fractional
open ShrincsGolfCandidate.CodeW Finset Shared RepairPool Windows Credit Coverage Measure
noncomputable section
set_option maxHeartbeats 5000000

def prepaid : ℚ := (6/1000)/(4*d .equal)
theorem prepaidRange : 0 ≤ prepaid ∧ prepaid < 1 := by decide +kernel

-- Recover the prepaid term also on histories above the threshold.
def shifted (pick : Pick) (l : Labelled) :=
  max 0 ((ratio pick l - prepaid)/(1-prepaid))

theorem shiftBound (x : ℚ) :
    min x 1 ≤ prepaid + (1-prepaid) * min (max 0 ((x-prepaid)/(1-prepaid))) 1 := by
  have h := sub_pos.mpr prepaidRange.2
  rw [mul_min_of_nonneg _ _ h.le, mul_one, ← min_add_add_left]
  apply le_min
  · apply (min_le_left _ _).trans
    rw [← sub_le_iff_le_add',← div_le_iff₀' h]
    exact le_max_right _ _
  · linarith only [min_le_right x (1:ℚ)]

def discount (pick : Pick) (l : Labelled) := (1-prepaid) * min (shifted pick l) 1

theorem discountRange (pick : Pick) (l : Labelled) :
    0 ≤ discount pick l ∧ discount pick l ≤ 1-prepaid := by
  have h := sub_pos.mpr prepaidRange.2
  exact ⟨mul_nonneg h.le (le_min (le_max_left _ _) zero_le_one),
    mul_le_of_le_one_right h.le (min_le_right _ _)⟩

def tail (pick : Pick) (l : Labelled) := highBill pick l * discount pick l

theorem highPos (pick : Pick) (l : Labelled) : 0 ≤ highBill pick l := by
  unfold highBill highRemainder
  split
  · simp
  · exact restPos pick l

theorem tailTighter (pick : Pick) (l : Labelled) :
    tail pick l ≤ highBill pick l * (1-prepaid) :=
  mul_le_mul_of_nonneg_left (discountRange pick l).2 (highPos pick l)

theorem discounted (pick : Pick) (l : Labelled) :
    detailed l ≤ prepaid * lightBill l + tail pick l + restored l := by
  by_cases h : total l ≤ 6/1000
  · have e : highBill pick l = 0 := by
      unfold highBill highRemainder
      unfold total at h
      rw [if_pos h,mul_zero]
    have q := thresholdRow pick l
    unfold tail
    rw [e,zero_mul]
    rw [e] at q
    exact q
  have e : highBill pick l = rest pick l := by
    unfold highBill highRemainder
    unfold total at h
    rw [if_neg h]
    rfl
  have b : rest pick l ≤ lightBill l :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (range pick l).1) l.entry.pos
  apply (runnerBound pick l).trans
  apply add_le_add_left
  apply (runnerClip pick l).trans
  apply (mul_le_mul_of_nonneg_left (shiftBound _) (restPos pick l)).trans
  rw [mul_add,mul_comm (rest pick l) prepaid,tail,e]
  exact add_le_add (mul_le_mul_of_nonneg_left b prepaidRange.1) le_rfl

theorem tailRows (a : Plan) (pick : Pick) :
    a.rows ≤ prepaid * a.sumBill lightBill + a.sumBill (tail pick) + a.sumBill restored := by
  simp only [Plan.rows,Plan.sumBill,Finset.sum_map_toList,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun H _ => discounted pick (a.label i H)

def tailMoment (pick : Pick) (c : Labelled → ℚ) (l : Labelled) :=
  highBill pick l * ((1-prepaid) * min (c l) 1)

theorem tailMomentBound (pick : Pick) (c : Labelled → ℚ) (l : Labelled)
    (h : 6/1000 < total l → Cert (shifted pick l) (c l)) :
    tail pick l ≤ tailMoment pick c l ∧ tailMoment pick c l ≤ highBill pick l := by
  by_cases ht : total l ≤ 6/1000
  · have e : highBill pick l = 0 := by
      unfold highBill highRemainder
      unfold total at ht
      rw [if_pos ht,mul_zero]
    simp [tail,tailMoment,e]
  have a := clipped (le_max_left _ _) (h (lt_of_not_ge ht))
  have b := (sub_pos.mpr prepaidRange.2).le
  constructor
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_min a (min_le_right _ _)) b) (highPos pick l)
  · exact mul_le_of_le_one_right (highPos pick l)
      ((mul_le_of_le_one_right b (min_le_right _ _)).trans (sub_le_self _ prepaidRange.1))

theorem momentTailRows (a : Plan) (pick : Pick) (c : Labelled → ℚ)
    (h : ∀ l, 6/1000 < total l → Cert (shifted pick l) (c l)) :
    a.rows ≤ prepaid * a.sumBill lightBill + a.sumBill (tailMoment pick c) +
      a.sumBill restored := by
  apply (tailRows a pick).trans
  apply add_le_add_left
  apply add_le_add_right
  exact sum_le_sum fun i _ => sum_le_sum fun H _ =>
    (tailMomentBound pick c _ (h (a.label i H))).1

theorem momentPayment {w : Row} (hw : w ∈ tightTable) (a : Plan)
    (pick : Pick) (c : Labelled → ℚ)
    (h : ∀ l, 6/1000 < total l → Cert (shifted pick l) (c l))
    {base left : ℤ} (option : (base,left) ∈ schedule w) (booked : ℚ)
    (fixed : booked ≤ (base:ℚ)/10^9 * (part true w).m)
    (light : a.sumBill lightBill ≤ 45/100 * (part true w).m)
    (joint : a.sumBill (tailMoment pick c) + a.sumBill restored + a.extra - booked ≤
      ((left:ℚ)-974400)/10^9 * (part true w).m) :
    a.rows ≤ Flex.active w - a.extra := by
  have k := mul_le_mul_of_nonneg_left light prepaidRange.1
  have t := mul_le_mul_of_nonneg_right lowPrice (targets w hw).1
  have fit := funds hw option fixed (le_refl _)
  have he : prepaid * (45/100) * (part true w).m ≤
      974400/10^9 * (part true w).m := t
  linarith only [momentTailRows a pick c h,k,he,fit,joint]

-- A completely rational choice of c obtains the exact clipped rate.
theorem identityCert (pick : Pick) (l : Labelled) :
    Cert (shifted pick l) (shifted pick l) :=
  ⟨le_max_left _ _,1,1,le_rfl,by decide,le_rfl⟩

#print axioms tailRows
#print axioms tailMomentBound
#print axioms momentPayment
end
end Short2755.Primary.Grid.Join.CoverageSplit.Fractional

import Menu
namespace Short2755.Primary.Grid.Join.CoverageSplit.Tilt
open ShrincsGolfCandidate.CodeW Finset Shared RepairPool Windows Credit Coverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000

-- Charge one first path. Only partners outside its initial group matter.
def rate (l : Labelled) (p : Pth l.width) : ℚ :=
  min 1 (outside l p / (4*d .equal))

def mass (l : Labelled) (p : Pth l.width) := l.entry.weight * oldLight l p
def tilted (l : Labelled) := ∑ p, mass l p * rate l p

theorem lightNN (l : Labelled) (p : Pth l.width) : 0 ≤ oldLight l p := by
  have hd := (repricing .equal).1
  exact le_min (l.paths p).direct.pos (by positivity)

theorem massSum (l : Labelled) : ∑ p, mass l p = lightBill l := by
  simp only [mass,lightBill,← mul_sum]

theorem partner (l : Labelled) (p : Pth l.width) :
    outside l p = ∑ q ∈ univ.filter (fun q => ¬Deep.before p q 2), oldLight l q := by
  unfold outside Deep.weight
  exact sub_eq_of_eq_add' (sum_filter_add_sum_filter_not _ _ _).symm

theorem rateBounds (l : Labelled) (p : Pth l.width) : 0 ≤ rate l p ∧ rate l p ≤ 1 := by
  have hd := (repricing .equal).1
  have h : 0 ≤ outside l p := by
    rw [partner]
    exact sum_nonneg fun q _ => lightNN l q
  exact ⟨le_min (by norm_num) (by positivity),min_le_left _ _⟩

theorem pairSum (l : Labelled) :
    topCost (oldLight l) = ∑ p, oldLight l p * outside l p := by
  simp only [topCost,partner,mul_sum]

-- Clipping every conditional partner charge at one costs no more than
-- the single global relief already available in the row.
theorem capLoss (l : Labelled) :
    topCost (oldLight l) - relief (∑ p, oldLight l p) ≤
      (∑ p, oldLight l p * rate l p) * (4*d .equal) := by
  let S := ∑ p, oldLight l p
  have hd := (repricing .equal).1
  have aux (p : Pth l.width) :
      outside l p - rate l p * (4*d .equal) ≤ max (S - 4*d .equal) 0 := by
    have q : outside l p ≤ S := sub_le_self _ (sum_nonneg fun i _ => lightNN l i)
    unfold rate
    rcases le_total 1 (outside l p / (4*d .equal)) with h|h
    · rw [min_eq_left h,one_mul]
      exact (sub_le_sub q (le_refl _)).trans (le_max_left _ _)
    · rw [min_eq_right h, div_mul_cancel₀ _ (by positivity),sub_self]
      exact le_max_right _ _
  have bound : S * max (S - 4*d .equal) 0 ≤ relief S := by
    unfold relief
    rcases le_total S (4*d .equal) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),mul_zero]
      exact sq_nonneg _
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_left (by linarith)]
      nlinarith [sq_nonneg (d .equal)]
  rw [sub_le_comm, pairSum,sum_mul,← sum_sub_distrib]
  apply le_trans _ bound
  unfold S
  rw [sum_mul]
  apply sum_le_sum
  intro p _
  rw [mul_assoc,← mul_sub]
  exact mul_le_mul_of_nonneg_left (aux p) (lightNN l p)
#print axioms capLoss

theorem tiltedSafe (l : Labelled) : detailed l ≤ tilted l + restored l := by
  have hd := (repricing .equal).1
  have he : RepairPool.light (old l.entry.paths) = ∑ p, oldLight l p := by
    rw [l.indexed,old,List.map_map]
    exact (sparse _ (fun k => (l.paths k).direct) l.unique (fun k hk => (l.zero k hk).1)).total
  have h := (div_le_iff₀ (show 0 < 4*d .equal by positivity)).mpr (capLoss l)
  rw [sub_div] at h
  have k := mul_le_mul_of_nonneg_left h l.entry.pos
  rw [bill,restored,he]
  unfold tilted mass topBill
  simp only [mul_assoc,← mul_sum]
  linarith only [k]

abbrev Pick := (l : Labelled) → Pth l.width
def mixed (pick : Pick) (l : Labelled) := min (tilted l) (runner pick l)

theorem mixSafe (pick : Pick) (l : Labelled) :
    detailed l ≤ mixed pick l + restored l := by
  rw [mixed,← min_add_add_right]
  exact le_min (tiltedSafe l) (runnerBound pick l)

-- On large histories, either estimate the outside mass or just the excess
-- of the capped partner rate over a chosen deductible.
def tail (l : Labelled) (t : ℚ) :=
  ∑ p, mass l p * max (rate l p - t) 0

theorem split (l : Labelled) (t : ℚ) :
    tilted l ≤ t * lightBill l + tail l t := by
  rw [←massSum,mul_sum,tail,←sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [mul_comm t,←mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (rate l p - t) 0])
    (mul_nonneg l.entry.pos (lightNN l p))

def cutoff : ℚ := 6/1000/(4*d .equal)
def leftover (pick : Pick) (l : Labelled) :=
  min (tail l cutoff) (highBill pick l)

theorem splitSafe (pick : Pick) (l : Labelled) :
    detailed l ≤ cutoff * lightBill l + leftover pick l + restored l := by
  rw [leftover,← min_add_add_left,← min_add_add_right]
  exact le_min ((tiltedSafe l).trans (add_le_add (split l cutoff) le_rfl))
    (thresholdRow pick l)

theorem splitRows (a : Plan) (pick : Pick) :
    a.rows ≤ cutoff * a.sumBill lightBill + a.sumBill (leftover pick) +
      a.sumBill restored := by
  simp only [Plan.rows,Plan.sumBill,Finset.sum_map_toList,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun H _ => splitSafe pick (a.label i H)

theorem pay {w : Row} (hw : w ∈ tightTable) (a : Plan) (pick : Pick)
    {base left : ℤ} (option : (base,left) ∈ schedule w) (booked : ℚ)
    (fixed : booked ≤ (base:ℚ)/10^9 * (part true w).m)
    (light : a.sumBill lightBill ≤ 45/100 * (part true w).m)
    (joint : a.sumBill (leftover pick) + a.sumBill restored + a.extra - booked ≤
      ((left:ℚ)-974400)/10^9 * (part true w).m) :
    a.rows ≤ Flex.active w - a.extra := by
  have hd := (repricing .equal).1
  have k := mul_le_mul_of_nonneg_left light (show 0 ≤ cutoff by unfold cutoff; positivity)
  have c := mul_le_mul_of_nonneg_right lowPrice (targets w hw).1
  have fit := funds hw option fixed (le_refl _)
  have h := splitRows a pick
  unfold cutoff at h k
  linarith only [h,k,c,fit,joint]
#print axioms mixSafe
#print axioms pay
end
end Short2755.Primary.Grid.Join.CoverageSplit.Tilt

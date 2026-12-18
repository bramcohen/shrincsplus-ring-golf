import PrefixCost
import TopCharge
namespace Short2755.Primary.Grid.Join.CoverageSplit
open ShrincsGolfCandidate.CodeW Finset Shared RepairPool Windows Credit Coverage Measure
noncomputable section
set_option maxHeartbeats 5000000

def outside (l : Labelled) (p : Pth l.width) :=
  (∑ q, oldLight l q) - Deep.weight p (oldLight l) 2

-- Restore the relief in the rest of the bill before using it at the top.
def restored (l : Labelled) := otherBill l +
  l.entry.weight * (relief (RepairPool.light (old l.entry.paths)) / (4*d .equal))

def runner (pick : (l : Labelled) → Pth l.width) (l : Labelled) :=
  min (topBill l) (l.entry.weight * outside l (pick l))

theorem runnerBound (pick : (l : Labelled) → Pth l.width) (l : Labelled) :
    detailed l ≤ runner pick l + restored l := by
  have hd := (repricing .equal).1
  have hv (p) : 0 ≤ oldLight l p :=
    le_min (l.paths p).direct.pos (by positivity)
  have he : RepairPool.light (old l.entry.paths) = ∑ p, oldLight l p := by
    rw [l.indexed,old,List.map_map]
    exact (sparse _ (fun k => (l.paths k).direct) l.unique (fun k hk => (l.zero k hk).1)).total
  have h : (topCost (oldLight l) - relief (∑ p, oldLight l p)) / (4*d .equal) ≤
      outside l (pick l) := oneBucket _ hv (pick l)
  have nn : 0 ≤ relief (∑ p, oldLight l p) := by unfold relief; positivity
  rw [bill,runner,restored,he,← min_add_add_right]
  apply le_min
  · exact add_le_add le_rfl (le_add_of_nonneg_right
      (mul_nonneg l.entry.pos (div_nonneg nn (by positivity))))
  · rw [sub_div] at h
    have t := mul_le_mul_of_nonneg_left h l.entry.pos
    rw [mul_sub] at t
    unfold topBill
    linarith only [t]

theorem runnerRows (a : Plan) (pick : (l : Labelled) → Pth l.width) :
    a.rows ≤ a.sumBill (runner pick) + a.sumBill restored := by
  simp only [Plan.rows,Plan.sumBill,Finset.sum_map_toList,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun H _ => runnerBound pick (a.label i H)
def lightBill (l : Labelled) := l.entry.weight * (∑ p, oldLight l p)
def highBill (pick : (l : Labelled) → Pth l.width) (l : Labelled) :=
  l.entry.weight * highRemainder (oldLight l) (pick l) (6/1000)

theorem thresholdRow (pick : (l : Labelled) → Pth l.width) (l : Labelled) :
    detailed l ≤ 6/1000/(4*d .equal) * lightBill l + highBill pick l + restored l := by
  have hd := (repricing .equal).1
  have hv (p) : 0 ≤ oldLight l p :=
    le_min (l.paths p).direct.pos (by positivity)
  have he : RepairPool.light (old l.entry.paths) = ∑ p, oldLight l p := by
    rw [l.indexed,old,List.map_map]
    exact (sparse _ (fun k => (l.paths k).direct) l.unique (fun k hk => (l.zero k hk).1)).total
  have h := mul_le_mul_of_nonneg_left
    (splitThreshold _ hv (pick l) (6/1000) (by norm_num)) l.entry.pos
  rw [sub_div] at h
  rw [bill,restored,he]
  unfold lightBill highBill topBill topCost
  unfold differentTop at h
  linarith only [h]

theorem thresholdRows (a : Plan) (pick : (l : Labelled) → Pth l.width) :
    a.rows ≤ 6/1000/(4*d .equal) * a.sumBill lightBill +
      a.sumBill (highBill pick) + a.sumBill restored := by
  simp only [Plan.rows,Plan.sumBill,Finset.sum_map_toList,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun H _ => thresholdRow pick (a.label i H)

theorem thresholdPayment {w : Row} (hw : w ∈ tightTable) (a : Plan)
    (pick : (l : Labelled) → Pth l.width)
    (light : a.sumBill lightBill ≤ 45/100 * (part true w).m)
    (high : a.sumBill (highBill pick) ≤ 1025/1000000 * (part true w).m)
    (rest : a.sumBill restored + a.extra ≤ (Flex.available w - 2/1000) * (part true w).m) :
    a.rows ≤ Flex.active w - a.extra := by
  have hd := (repricing .equal).1
  have h := mul_le_mul_of_nonneg_right budget (targets w hw).1
  have k := mul_le_mul_of_nonneg_left light
    (show 0 ≤ (6:ℚ)/1000/(4*d .equal) by positivity)
  unfold Flex.active
  linarith only [thresholdRows a pick,h,k,high,rest]
#print axioms runnerRows
#print axioms thresholdPayment
end
end Short2755.Primary.Grid.Join.CoverageSplit

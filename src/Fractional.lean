import Runner
namespace Short2755.Primary.Grid.Join.CoverageSplit.Fractional
open ShrincsGolfCandidate.CodeW Finset Shared RepairPool Windows Credit Coverage Measure
noncomputable section
set_option maxHeartbeats 5000000

-- Certificates avoid rounding down irrational powers.
structure Cert (z c : ℚ) : Prop where
  pos : 0 ≤ c
  rate : ∃ k n : ℕ, k ≤ n ∧ n ≠ 0 ∧ z ^ k ≤ c ^ n

theorem clipped {z c : ℚ} (hz : 0 ≤ z) (h : Cert z c) : min z 1 ≤ c := by
  obtain ⟨k,n,hk,hn,hc⟩ := h.rate
  apply le_of_pow_le_pow_left₀ hn h.pos
  apply le_trans _ hc
  exact (pow_le_pow_of_le_one (le_min hz zero_le_one) (min_le_right _ _) hk).trans
    (pow_le_pow_left₀ (le_min hz zero_le_one) (min_le_left _ _) _)

abbrev Pick := (l : Labelled) → Pth l.width
def total (l : Labelled) := ∑ p, oldLight l p
def bucket (pick : Pick) (l : Labelled) := Deep.weight (pick l) (oldLight l) 2
def ratio (pick : Pick) (l : Labelled) := (total l + bucket pick l)/(4*d .equal)
def rest (pick : Pick) (l : Labelled) := l.entry.weight * outside l (pick l)

theorem oldPos (l : Labelled) (p : Pth l.width) : 0 ≤ oldLight l p := by
  have hd := (repricing .equal).1
  exact le_min (l.paths p).direct.pos (by positivity)

theorem range (pick : Pick) (l : Labelled) :
    0 ≤ bucket pick l ∧ bucket pick l ≤ total l := by
  constructor
  · exact sum_nonneg fun p _ => oldPos l p
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => oldPos l p)

theorem restPos (pick : Pick) (l : Labelled) : 0 ≤ rest pick l :=
  mul_nonneg l.entry.pos (sub_nonneg.mpr (range pick l).2)

theorem ratioPos (pick : Pick) (l : Labelled) : 0 ≤ ratio pick l := by
  have hd := (repricing .equal).1
  obtain ⟨a,b⟩ := range pick l
  exact div_nonneg (add_nonneg (a.trans b) a) (by positivity)

theorem runnerClip (pick : Pick) (l : Labelled) :
    runner pick l ≤ rest pick l * min (ratio pick l) 1 := by
  have hd := (repricing .equal).1
  have h : topCost (oldLight l) ≤ total l ^ 2 - bucket pick l ^ 2 :=
    excludeBucket _ (oldPos l) (pick l)
  rw [mul_min_of_nonneg _ _ (restPos pick l),mul_one]
  refine le_min ((min_le_left _ _).trans ?_) (min_le_right _ _)
  calc
    topBill l ≤ l.entry.weight * ((total l ^ 2 - bucket pick l ^ 2) / (4*d .equal)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (by positivity)) l.entry.pos
    _ = _ := by
      change _ = l.entry.weight * (total l - bucket pick l) * ratio pick l
      unfold ratio
      ring

theorem runnerRate (pick : Pick) (l : Labelled) {c : ℚ} (h : Cert (ratio pick l) c) :
    runner pick l ≤ rest pick l * c :=
  (runnerClip pick l).trans (mul_le_mul_of_nonneg_left
    (clipped (ratioPos pick l) h) (restPos pick l))

def moment (pick : Pick) (c : Labelled → ℚ) (l : Labelled) := rest pick l * c l

theorem momentRows (a : Plan) (pick : Pick) (c : Labelled → ℚ)
    (h : ∀ l, Cert (ratio pick l) (c l)) :
    a.rows ≤ a.sumBill (moment pick c) + a.sumBill restored := by
  apply (runnerRows a pick).trans
  apply add_le_add_left
  exact sum_le_sum fun i _ => sum_le_sum fun H _ => runnerRate pick _ (h (a.label i H))

#print axioms runnerRate
#print axioms momentRows
end
end Short2755.Primary.Grid.Join.CoverageSplit.Fractional

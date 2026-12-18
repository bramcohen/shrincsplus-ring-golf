import SplitCost
namespace Short2755.Primary.Grid.Join.CoverageSplit
open ShrincsGolfCandidate.CodeW Finset Shared RepairPool EndPairs
open scoped Classical
set_option maxHeartbeats 6000000
variable {U : ℕ}
noncomputable section
def differentTop (v : Pth U → ℚ) :=
  ∑ p, ∑ q ∈ univ.filter (fun q => ¬Deep.before p q 2), v p * v q

-- Retaining even one whole bucket gives a lower bound on the same-top square.
theorem excludeBucket (v : Pth U → ℚ) (hv : ∀ p, 0 ≤ v p) (a : Pth U) :
    differentTop v ≤ (∑ p, v p)^2 - (Deep.weight a v 2)^2 := by
  let B := univ.filter (fun p => Deep.before a p 2)
  have sub (p) (hp : p ∈ B) : B ⊆ univ.filter (fun q => Deep.before p q 2) := by
    intro q hq
    have h := (mem_filter.mp hp).2
    have k := (mem_filter.mp hq).2
    exact mem_filter.mpr ⟨mem_univ _,h.1.symm.trans k.1,
      fun i hi => (h.2 i hi).symm.trans (k.2 i hi)⟩
  have nn (p q) := mul_nonneg (hv p) (hv q)
  unfold differentTop Deep.weight
  rw [le_sub_iff_add_le, sq, sq, sum_mul, sum_mul]
  simp only [mul_sum]
  have hh : (∑ p ∈ B, ∑ q ∈ B, v p * v q) ≤
      ∑ p, ∑ q ∈ univ.filter (fun q => Deep.before p q 2), v p * v q := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ B)
      (fun p _ _ => sum_nonneg (fun q _ => nn p q)))
    exact sum_le_sum fun p hp => sum_le_sum_of_subset_of_nonneg (sub p hp) (fun q _ _ => nn p q)
  apply le_trans (add_le_add le_rfl hh)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [add_comm,sum_filter_add_sum_filter_not]

theorem oneBucket (v : Pth U → ℚ) (hv : ∀ p, 0 ≤ v p) (a : Pth U) :
    (differentTop v - relief (∑ p, v p)) / (4*d .equal) ≤
      (∑ p, v p) - Deep.weight a v 2 := by
  have hd := (repricing .equal).1
  have he := excludeBucket v hv a
  have hb : Deep.weight a v 2 ≤ ∑ p, v p :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => hv p)
  rw [div_le_iff₀ (by positivity : (0:ℚ) < 4*d .equal)]
  unfold relief
  rcases le_total (∑ p, v p) (2*d .equal) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    nlinarith only [he,mul_nonneg (sub_nonneg.mpr hb)
      (show 0 ≤ 4*d .equal - (∑ p, v p) - Deep.weight a v 2 by linarith)]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith only [he,sq_nonneg (Deep.weight a v 2 - 2*d .equal)]
def highRemainder (v : Pth U → ℚ) (a : Pth U) (t : ℚ) :=
  if (∑ p, v p) ≤ t then 0 else (∑ p, v p) - Deep.weight a v 2

theorem splitThreshold (v : Pth U → ℚ) (hv : ∀ p, 0 ≤ v p) (a : Pth U)
    (t : ℚ) (ht : 0 ≤ t) :
    (differentTop v - relief (∑ p, v p)) / (4*d .equal) ≤
      t / (4*d .equal) * (∑ p, v p) + highRemainder v a t := by
  have hd := (repricing .equal).1
  have hs : 0 ≤ ∑ p, v p := sum_nonneg (fun p _ => hv p)
  unfold highRemainder
  split_ifs with h
  · rw [add_zero, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hr : 0 ≤ relief (∑ p, v p) := sq_nonneg _
    nlinarith only [excludeBucket v hv a,hr,sq_nonneg (Deep.weight a v 2),
      mul_le_mul_of_nonneg_right h hs]
  · exact (oneBucket v hv a).trans (le_add_of_nonneg_left (by positivity))

theorem budget : (6/1000:ℚ) / (4*d .equal) * (45/100) + 1025/1000000 ≤ 2/1000 :=
  by decide +kernel
#print axioms splitThreshold
#print axioms budget
#print axioms excludeBucket
#print axioms oneBucket
end
end Short2755.Primary.Grid.Join.CoverageSplit
